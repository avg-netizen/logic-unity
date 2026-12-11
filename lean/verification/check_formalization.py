#!/usr/bin/env python3
"""Build the formalization's complete local import closure, then audit its axioms.

Each local module is built separately in dependency order. In particular, the
large inherited moment certificate never competes with another local compiler.
Public dependencies retain the main package's exact Lean and mathlib pins.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tomllib


PROJECT = Path(__file__).resolve().parent
SOURCE = PROJECT.parent
UPSTREAM_MODULES = ("OriginalProblems.Patterns", "Proofs.N27.Presents")


def local_source(module: str) -> Path:
    if module.startswith("LogicUnity."):
        return SOURCE.joinpath(*module.split(".")).with_suffix(".lean")
    if module in UPSTREAM_MODULES:
        return PROJECT.joinpath("upstream", *module.split(".")).with_suffix(".lean")
    raise RuntimeError(f"Unconfigured local module: {module}")


def verify_upstream_sources() -> list[dict]:
    """Require the verification mirror to match its exact upstream Git blob."""
    entries = json.loads((PROJECT / "upstream/sources.json").read_text())
    if [entry["module"] for entry in entries] != list(UPSTREAM_MODULES):
        raise RuntimeError("Unexpected upstream mirror modules")
    for entry in entries:
        data = local_source(entry["module"]).read_bytes()
        blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        if (blob != entry["blob"] or len(data) != entry["bytes"] or
                hashlib.sha256(data).hexdigest() != entry["sha256"]):
            raise RuntimeError(f"Upstream source mismatch: {entry['module']}")
    return entries


def without_comments_and_strings(source: str) -> str:
    """Preserve line boundaries while skipping Lean's nested comments and strings."""
    out: list[str] = []
    index = depth = 0
    quoted = False
    while index < len(source):
        pair = source[index:index + 2]
        char = source[index]
        if depth:
            if pair == "/-":
                depth += 1
                index += 2
                continue
            if pair == "-/":
                depth -= 1
                index += 2
                continue
            out.append("\n" if char == "\n" else " ")
        elif quoted:
            if char == "\\":
                out.extend("\n" if c == "\n" else " " for c in source[index:index + 2])
                index += 2
                continue
            if char == '"':
                quoted = False
            out.append("\n" if char == "\n" else " ")
        elif pair == "/-":
            depth = 1
            out.append(" ")
            index += 2
            continue
        elif pair == "--":
            end = source.find("\n", index)
            index = len(source) if end == -1 else end
            continue
        elif char == '"':
            quoted = True
            out.append(" ")
        else:
            out.append(char)
        index += 1
    return "".join(out)


def import_plan(targets: list[str]) -> tuple[list[str], list[str]]:
    ordered: list[str] = []
    seen: set[str] = set()
    active: set[str] = set()
    external: set[str] = set()

    def visit(module: str) -> None:
        if module in seen:
            return
        if module in active:
            raise RuntimeError(f"Import cycle at {module}")
        if not module.startswith("LogicUnity.") and module not in UPSTREAM_MODULES:
            if not module.startswith("Mathlib."):
                raise RuntimeError(f"Unconfigured external import: {module}")
            external.add(module)
            return
        active.add(module)
        path = local_source(module)
        for line in without_comments_and_strings(path.read_text()).splitlines():
            match = re.match(r"^\s*(?:(?:public|private)\s+)?import\s+(.+)$", line)
            if match:
                for dependency in match.group(1).split("--", 1)[0].split():
                    visit(dependency)
        active.remove(module)
        seen.add(module)
        ordered.append(module)

    for target in targets:
        visit(target)
    return ordered, sorted(external)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", action="store_true", help="fetch the exact public import cache first")
    parser.add_argument("--plan", action="store_true", help="print the import plan without compiling")
    parser.add_argument("--receipt", type=Path, help="write a successful build and axiom-audit receipt")
    args = parser.parse_args()
    upstream_sources = verify_upstream_sources()
    config = tomllib.loads((PROJECT / "lakefile.toml").read_text())
    toolchain = (SOURCE / "lean-toolchain").read_text().strip()
    if (PROJECT / "lean-toolchain").read_text().strip() != toolchain:
        raise RuntimeError("Verification and main package Lean toolchains differ")
    main_config = tomllib.loads((SOURCE / "lakefile.toml").read_text())
    main_mathlib = next(p["rev"] for p in main_config["require"] if p["name"] == "mathlib")
    if config["require"][0]["rev"] != main_mathlib:
        raise RuntimeError("Verification and main package mathlib revisions differ")
    manifest = json.loads((PROJECT / "lake-manifest.json").read_text())
    manifest_mathlib = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
    if manifest_mathlib != main_mathlib:
        raise RuntimeError("The verification manifest does not match the pinned mathlib revision")
    targets = config["defaultTargets"]
    modules, external = import_plan(targets)
    if args.plan:
        print(json.dumps({"targets": targets, "local_modules": modules, "mathlib_imports": external}, indent=2))
        return

    env = dict(os.environ)
    env.setdefault("LEAN_NUM_THREADS", "1")

    def run(*command: str, capture: bool = False) -> subprocess.CompletedProcess[str]:
        return subprocess.run(command, cwd=PROJECT, env=env, check=True, text=True,
                              capture_output=capture)

    version = run("lean", "--version", capture=True).stdout.strip()
    expected_version = toolchain.split(":", 1)[1].removeprefix("v")
    if not version.startswith(f"Lean (version {expected_version},"):
        raise RuntimeError(f"Expected {toolchain}; found {version}")
    print(version, flush=True)
    if args.cache:
        run("lake", "exe", "cache", "get", *external)
    for index, module in enumerate(modules, 1):
        print(f"[{index}/{len(modules)}] {module}", flush=True)
        run("lake", "--quiet", "build", module)
    audit = run("lake", "env", "lean", "AxiomAudit.lean", capture=True)
    print(audit.stdout, end="", flush=True)
    if audit.stderr:
        print(audit.stderr, end="", flush=True)
    match = re.search(r"Axiom audit passed for (\d+) theorems", audit.stdout)
    if match is None:
        raise RuntimeError("The Lean axiom audit did not return its success receipt")
    if args.receipt:
        sources = {}
        for module in modules:
            path = local_source(module)
            sources[str(path.relative_to(SOURCE))] = hashlib.sha256(path.read_bytes()).hexdigest()
        for name in ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "AxiomAudit.lean", "check_formalization.py", "upstream/sources.json"]:
            path = PROJECT / name
            sources[str(path.relative_to(SOURCE))] = hashlib.sha256(path.read_bytes()).hexdigest()
        receipt = {
            "checked_at_utc": datetime.now(timezone.utc).isoformat(),
            "lean_version": version,
            "toolchain": toolchain,
            "mathlib_revision": config["require"][0]["rev"],
            "targets": targets,
            "local_modules_checked": len(modules),
            "theorems_audited": int(match.group(1)),
            "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "result": "passed",
            "upstream_sources": upstream_sources,
            "source_sha256": sources,
        }
        args.receipt.parent.mkdir(parents=True, exist_ok=True)
        args.receipt.write_text(json.dumps(receipt, indent=2) + "\n")


if __name__ == "__main__":
    main()
