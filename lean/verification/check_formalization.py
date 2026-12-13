#!/usr/bin/env python3
"""Build the formalization's complete local import closure, then audit its axioms.

Each local module is built separately in dependency order. In particular, the
large inherited moment certificate never competes with another local compiler.
Public dependencies retain the main package's exact Lean and mathlib pins.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
from functools import cache
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tomllib

import prepare_lineages_overlay as overlay


PROJECT = Path(__file__).resolve().parent
SOURCE = PROJECT.parent
UPSTREAM_MODULES = ("OriginalProblems.Patterns", "Proofs.N27.Presents")
TRANSFER_AUDIT = "transfer/AxiomAudit.lean"


@cache
def overlay_modules() -> dict[str, dict]:
    entries = json.loads(overlay.MANIFEST.read_text())["files"]
    return {".".join(Path(e["path"]).with_suffix("").parts[1:]): e for e in entries}


def local_source(module: str) -> Path:
    if module.startswith("LogicUnity."):
        return SOURCE.joinpath(*module.split(".")).with_suffix(".lean")
    if module in UPSTREAM_MODULES or module in overlay_modules():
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


def lean_imports(source: str) -> list[str]:
    """Read Lean's module header independently of physical line boundaries.

    Lean 4.32 accepts ``[public] [meta] import [all] Module`` after
    optional ``module`` and ``prelude`` directives. Each import command
    names one module. Stop at the first body command, so quotations or
    strings in declarations cannot invent dependencies. Unsupported import
    modifiers and module identifiers fail closed instead of being omitted.
    """
    tokens = re.findall(r"\S+", without_comments_and_strings(source.lstrip("\ufeff")))
    index = 0
    if index < len(tokens) and tokens[index] == "module":
        index += 1
    if index < len(tokens) and tokens[index] == "prelude":
        index += 1
    imports: list[str] = []
    modifiers = {"public", "meta", "private", "protected", "unsafe", "noncomputable"}
    reserved = modifiers | {"module", "prelude", "import", "all"}
    allowed_modifiers = {(), ("public",), ("meta",), ("public", "meta")}
    while index < len(tokens):
        prefix: list[str] = []
        while index < len(tokens) and tokens[index] in modifiers:
            prefix.append(tokens[index])
            index += 1
        if index >= len(tokens) or tokens[index] != "import":
            if index < len(tokens) and tokens[index] in {"module", "prelude", "all"}:
                raise RuntimeError(f"Unexpected Lean header token: {tokens[index]}")
            break
        if tuple(prefix) not in allowed_modifiers:
            raise RuntimeError(f"Unsupported import modifiers: {' '.join(prefix)}")
        index += 1
        if index < len(tokens) and tokens[index] == "all":
            index += 1
        if index >= len(tokens):
            raise RuntimeError("Missing module name after import")
        module = tokens[index]
        if module in reserved or not re.fullmatch(r"[\w]+(?:\.[\w]+)*", module):
            raise RuntimeError(f"Unsupported import token: {module}")
        imports.append(module)
        index += 1
    return imports


def import_plan(targets: list[str], *, transfer: bool = False) -> tuple[list[str], list[str]]:
    upstream = overlay_modules() if transfer else UPSTREAM_MODULES
    ordered: list[str] = []
    seen: set[str] = set()
    active: set[str] = set()
    external: set[str] = set()

    def visit(module: str) -> None:
        if module in seen:
            return
        if module in active:
            raise RuntimeError(f"Import cycle at {module}")
        if not module.startswith("LogicUnity.") and module not in upstream:
            if not module.startswith("Mathlib."):
                raise RuntimeError(f"Unconfigured external import: {module}")
            external.add(module)
            return
        active.add(module)
        path = local_source(module)
        for dependency in lean_imports(path.read_text()):
            visit(dependency)
        active.remove(module)
        seen.add(module)
        ordered.append(module)

    for target in targets:
        visit(target)
    return ordered, sorted(external)


def transfer_targets() -> list[str]:
    source = without_comments_and_strings((PROJECT / TRANSFER_AUDIT).read_text())
    targets = re.findall(r"^import (LogicUnity[.][.\w]+)$", source, re.M)
    if not targets:
        raise RuntimeError("Empty transfer audit")
    return targets


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", action="store_true", help="fetch the exact public import cache first")
    parser.add_argument("--plan", action="store_true", help="print the import plan without compiling")
    parser.add_argument("--receipt", type=Path, help="write a successful build and axiom-audit receipt")
    parser.add_argument("--transfer", action="store_true",
                        help="verify the cross-repository round with the pinned Lineages overlay")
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
    audit_file = "AxiomAudit.lean"
    extra_files = []
    if args.transfer:
        audit_file = TRANSFER_AUDIT
        commit, count, _ = overlay.prepare(PROJECT / "upstream", None)
        extra_files = ["prepare_lineages_overlay.py", "upstream/lineages-overlay.json"]
        upstream_sources = [{"commit": commit, "verified_files": count,
                             "manifest": "upstream/lineages-overlay.json"}]
        targets = transfer_targets()
    modules, external = import_plan(targets, transfer=args.transfer)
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
    # Lake can check cached targets together without starting any compiler.
    # Split a stale group in dependency order down to single-module builds.
    def build_serial(batch: list[str]) -> None:
        if len(batch) == 1:
            print("Building", batch[0], flush=True)
            run("lake", "--quiet", "build", "+" + batch[0])
            return
        probe = subprocess.run(["lake", "--quiet", "--no-build", "build",
                                *("+" + m for m in batch)], cwd=PROJECT, env=env,
                               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        if probe.returncode:
            mid = len(batch) // 2
            build_serial(batch[:mid])
            build_serial(batch[mid:])
        else:
            print(f"Lake verified {len(batch)} cached targets through {batch[-1]}", flush=True)

    if args.transfer:
        build_serial(modules)
    else:
        for index, module in enumerate(modules, 1):
            print(f"[{index}/{len(modules)}] {module}", flush=True)
            run("lake", "--quiet", "build", module)
    try:
        audit = run("lake", "env", "lean", audit_file, capture=True)
    except subprocess.CalledProcessError as error:
        print(error.stdout, error.stderr, flush=True)
        raise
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
        for name in ["lean-toolchain", "lakefile.toml", "lake-manifest.json", audit_file, "check_formalization.py", "upstream/sources.json", *extra_files]:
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
