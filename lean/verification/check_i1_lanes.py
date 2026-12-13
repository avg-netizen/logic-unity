#!/usr/bin/env python3
"""Rebuild the I1 lane closure, elaborate its suite, and audit every owned constant.

The baseline scope checks the 89 modules present at ed5b43c. The default scope
includes the cumulative Dec12 suite and every current A7/A8 module. Receipts are
written only after successful compilation, axiom auditing, and unchanged-input
checks. No source or dependency pin is changed by a verification run.
"""
from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tomllib
import zipfile

import check_formalization as core
import prepare_lineages_overlay as overlay

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent
ROOT = SOURCE.parent
BASELINE = HERE / "i1/lane-baseline.json"
SUITE = HERE / "i1/Dec12ResearchSuite.lean"
AUDIT = HERE / "i1/LaneAxiomAudit.lean"
ALLOWED = ["propext", "Classical.choice", "Quot.sound"]


def lane_modules() -> list[str]:
    return sorted(".".join(p.relative_to(SOURCE).with_suffix("").parts)
                  for lane in ("AstraA7", "AstraA8")
                  for p in (SOURCE / "LogicUnity/Lanes" / lane).rglob("*.lean"))


def audit_source(modules: list[str]) -> str:
    imports = "".join(f"import {module}\n" for module in modules)
    return imports + r'''
import Lean

/- Audit ownership by the compiled module, including private helpers, generated
   declarations, and definitions that contain proofs. This uses the same axiom
   collector as #print axioms, rather than a source-level theorem-name parser. -/
open Lean in
run_cmd do
  let env ← getEnv
  let owned := fun n : Name =>
    n.toString.startsWith "LogicUnity.Lanes.AstraA7." ||
    n.toString.startsWith "LogicUnity.Lanes.AstraA8."
  let modules := env.header.moduleNames.filter owned
  let declarations := env.constants.toList.filter fun (name, _) =>
    match env.getModuleIdxFor? name with
    | some i => owned env.header.moduleNames[i]!
    | none => false
  let declarations := declarations.toArray.qsort fun a b => Name.lt a.1 b.1
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut theorems : Nat := 0
  let mut privateHelpers : Nat := 0
  for (name, info) in declarations do
    if let .thmInfo _ := info then theorems := theorems + 1
    if name.toString.startsWith "_private." then
      privateHelpers := privateHelpers + 1
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Disallowed axiom {ax} in {name}"
    logInfo m!"I1_AXIOMS {name}: {axioms}"
  if declarations.size == 0 || theorems == 0 then
    throwError "Empty lane axiom audit"
  logInfo m!"I1_LANE_AUDIT {modules.size} {declarations.size} {theorems} {privateHelpers}"
'''


def synchronize(modules: list[str]) -> None:
    """Explicit maintenance operation; ordinary verification never rewrites input."""
    old = SUITE.read_text()
    imported = set(core.lean_imports(old))
    extra = [m for m in modules if m not in imported]
    if extra:
        SUITE.write_text(old.rstrip() + "\n\n/- Centralized A7/A8 coverage. -/\n" +
                         "".join(f"import {m}\n" for m in extra))
    AUDIT.write_text(audit_source(modules))


def hash_inputs(paths: set[Path]) -> dict[str, str]:
    return {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(paths)}


def input_paths(ordered: list[str]) -> set[Path]:
    sources = {core.local_source(m) for m in ordered}
    sources.update({BASELINE, SUITE, AUDIT, Path(__file__).resolve(),
                    HERE / "check_formalization.py", HERE / "prepare_lineages_overlay.py",
                    HERE / "upstream/sources.json", HERE / "upstream/lineages-overlay.json",
                    HERE / "test_i1_imports.py", HERE / "test_i1_axioms.py",
                    HERE / "test_i1_receipt.py",
                    HERE / "verify_i1_receipt.py"})
    for location in (HERE, SOURCE):
        sources.update(location / f for f in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"))
    return sources


def dependency_pins(manifest: dict) -> dict[str, str]:
    revisions = {}
    for package in manifest["packages"]:
        path = HERE / ".lake/packages" / package["name"]
        revision = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
        if revision != package["rev"]:
            raise RuntimeError(f"Dependency pin mismatch: {package['name']}")
        dirty = subprocess.check_output(["git", "-C", str(path), "status", "--porcelain",
                                         "--untracked-files=all"], text=True)
        if dirty:
            raise RuntimeError(f"Modified or untracked dependency inputs: {package['name']}")
        revisions[package["name"]] = revision
    return revisions


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    scopes = parser.add_mutually_exclusive_group()
    scopes.add_argument("--baseline", action="store_true")
    scopes.add_argument("--lanes-only", action="store_true",
                        help="check every current lane module before the cumulative suite")
    parser.add_argument("--sync", action="store_true", help="synchronize suite/audit, then exit")
    parser.add_argument("--plan", action="store_true")
    parser.add_argument("--cache", action="store_true")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--receipt", type=Path, default=HERE / "results/i1-lanes-recovery.json")
    args = parser.parse_args()
    scope = "baseline" if args.baseline else "lanes" if args.lanes_only else "cumulative"
    if args.jobs < 1 or args.jobs > 4:
        parser.error("--jobs must be between 1 and 4")
    inventory = lane_modules()
    original = json.loads(BASELINE.read_text())
    modules = original["modules"] if args.baseline else inventory
    if not modules or not set(modules).issubset(inventory):
        raise RuntimeError("Missing baseline lane modules")
    if args.sync:
        synchronize(modules)
        print(f"Synchronized {len(modules)} lane modules")
        return
    if AUDIT.read_text() != audit_source(modules):
        raise RuntimeError("Lane audit inventory differs; run --sync for the selected scope")
    suite_imports = core.lean_imports(SUITE.read_text())
    if not set(modules).issubset(suite_imports):
        raise RuntimeError("The Dec12 suite omits lane modules")
    for module in modules:
        text = core.without_comments_and_strings(core.local_source(module).read_text())
        if re.search(r"\b(sorry|admit|native_decide|axiom)\b", text):
            raise RuntimeError(f"Forbidden proof token in {module}")
    overlay_commit, overlay_count, _ = overlay.prepare(HERE / "upstream", None)
    core.verify_upstream_sources()
    targets = modules if scope != "cumulative" else list(dict.fromkeys([*modules, *suite_imports]))
    ordered, external = core.import_plan(targets, transfer=True)
    main_config = tomllib.loads((SOURCE / "lakefile.toml").read_text())
    config = tomllib.loads((HERE / "lakefile.toml").read_text())
    pin = next(p["rev"] for p in main_config["require"] if p["name"] == "mathlib")
    if next(p["rev"] for p in config["require"] if p["name"] == "mathlib") != pin:
        raise RuntimeError("Main and verification mathlib pins differ")
    toolchain = (SOURCE / "lean-toolchain").read_text().strip()
    if (HERE / "lean-toolchain").read_text().strip() != toolchain:
        raise RuntimeError("Main and verification Lean toolchains differ")
    manifest = json.loads((HERE / "lake-manifest.json").read_text())
    if next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib") != pin:
        raise RuntimeError("Manifest mathlib pin differs")
    if args.plan:
        print(json.dumps({"scope": scope,
                          "lane_modules": modules, "local_modules": ordered,
                          "mathlib_imports": external}, indent=2))
        return
    sources = input_paths(ordered)
    before = hash_inputs(sources)
    env = dict(os.environ)
    env.setdefault("LEAN_NUM_THREADS", "1")
    receipt = args.receipt.resolve()
    receipt.parent.mkdir(parents=True, exist_ok=True)
    logdir = receipt.parent / (receipt.stem + "-commands")
    logdir.mkdir(exist_ok=True)
    records = []

    def run(command: list[str], name: str) -> tuple[str, dict]:
        result = subprocess.run(command, cwd=HERE, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = logdir / (name + ".txt")
        log.write_text(result.stdout)
        record = {"command": command, "exit_code": result.returncode,
                  "log": str(log.relative_to(ROOT)),
                  "sha256": hashlib.sha256(log.read_bytes()).hexdigest()}
        if result.returncode:
            print(result.stdout, flush=True)
            raise RuntimeError(f"Command failed: {command}; see {log}")
        return result.stdout, record

    version, record = run(["lean", "--version"], "compiler")
    records.append(record)
    expected = toolchain.split(":", 1)[1].removeprefix("v")
    if not version.startswith(f"Lean (version {expected},"):
        raise RuntimeError(f"Wrong Lean compiler: {version}")
    if args.cache:
        _, record = run(["lake", "exe", "cache", "get", *external], "cache")
        records.append(record)
    dependency_revisions = dependency_pins(manifest)
    dependencies = {m: set(core.lean_imports(core.local_source(m).read_text())) & set(ordered)
                    for m in ordered}
    completed: set[str] = set()
    remaining = list(ordered)
    running = {}
    print(version.strip(), flush=True)
    probe_command = ["lake", "--quiet", "--no-build", "build", *("+" + m for m in ordered)]
    probe = subprocess.run(probe_command, cwd=HERE, env=env, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if probe.returncode == 0:
        log = logdir / "cached-closure.txt"
        log.write_text(probe.stdout)
        records.append({"command": probe_command, "exit_code": 0,
                        "log": str(log.relative_to(ROOT)),
                        "sha256": hashlib.sha256(log.read_bytes()).hexdigest()})
        completed.update(ordered)
        remaining.clear()
        print(f"Lake verified all {len(ordered)} cached local targets", flush=True)
    else:
        # Recheck existing artifacts in bounded groups, so adding one new lane
        # does not need hundreds of individual cached Lake invocations.
        artifacts = HERE / ".lake/build/lib/lean"
        candidates = [m for m in ordered
                      if artifacts.joinpath(*m.split(".")).with_suffix(".olean").is_file()
                      and artifacts.joinpath(*m.split(".")).with_suffix(".trace").is_file()]
        for index in range(0, len(candidates), 64):
            batch = candidates[index:index + 64]
            command = ["lake", "--quiet", "--no-build", "build", *("+" + m for m in batch)]
            checked = subprocess.run(command, cwd=HERE, env=env, text=True,
                                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if checked.returncode == 0:
                log = logdir / f"cached-group-{index:04}.txt"
                log.write_text(checked.stdout)
                records.append({"command": command, "exit_code": 0,
                                "log": str(log.relative_to(ROOT)),
                                "sha256": hashlib.sha256(log.read_bytes()).hexdigest()})
                completed.update(batch)
        remaining = [m for m in ordered if m not in completed]
        print(f"Lake verified {len(completed)} cached targets; {len(remaining)} need builds", flush=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while remaining or running:
            for module in list(remaining):
                if len(running) >= args.jobs:
                    break
                if dependencies[module] <= completed:
                    future = pool.submit(run, ["lake", "--quiet", "build", "+" + module], module)
                    running[future] = module
                    remaining.remove(module)
            if not running:
                raise RuntimeError("Dependency scheduler stalled")
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in done:
                module = running.pop(future)
                _, record = future.result()
                records.append(record)
                completed.add(module)
                print(f"[{len(completed)}/{len(ordered)}] {module}", flush=True)
    if scope == "cumulative":
        _, record = run(["lake", "env", "lean", str(SUITE.relative_to(HERE))], "suite")
        records.append(record)
    audit, record = run(["lake", "env", "lean", str(AUDIT.relative_to(HERE))], "axioms")
    records.append(record)
    matches = re.findall(r"I1_LANE_AUDIT (\d+) (\d+) (\d+) (\d+)", audit)
    if len(matches) != 1 or int(matches[0][0]) != len(modules):
        raise RuntimeError("Missing or incomplete Lean axiom audit receipt")
    audit_counts = list(map(int, matches[0]))
    if hash_inputs(sources) != before or lane_modules() != inventory:
        raise RuntimeError("Verification inputs or lane inventory changed during the run")
    if dependency_pins(manifest) != dependency_revisions:
        raise RuntimeError("Dependency revisions changed during verification")
    archive = receipt.with_suffix(".logs.zip")
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED) as bundle:
        for record in sorted(records, key=lambda r: r["log"]):
            data = (ROOT / record["log"]).read_bytes()
            if hashlib.sha256(data).hexdigest() != record["sha256"]:
                raise RuntimeError(f"Command log changed: {record['log']}")
            entry = zipfile.ZipInfo(record["log"])
            entry.compress_type = zipfile.ZIP_DEFLATED
            bundle.writestr(entry, data)
    transcript = receipt.with_suffix(".axioms.txt")
    transcript.write_text(audit)
    result = {"result": "passed", "scope": scope, "suite_elaborated": scope == "cumulative",
              "checked_at_utc": datetime.now(timezone.utc).isoformat(),
              "source_base": original["source_base"], "lean_version": version.strip(),
              "toolchain": toolchain, "mathlib_revision": pin,
              "dependency_revisions": dependency_revisions,
              "local_modules_checked": len(ordered), "lane_modules": modules,
              "lane_modules_audited": audit_counts[0], "declarations_audited": audit_counts[1],
              "theorems_audited": audit_counts[2], "private_helpers_audited": audit_counts[3],
              "allowed_axioms": ALLOWED, "upstream_overlay_commit": overlay_commit,
              "upstream_overlay_files": overlay_count, "source_sha256": before,
              "command_logs_archive": str(archive.relative_to(ROOT)),
              "command_logs_archive_sha256": hashlib.sha256(archive.read_bytes()).hexdigest(),
              "axiom_transcript": str(transcript.relative_to(ROOT)),
              "axiom_transcript_sha256": hashlib.sha256(transcript.read_bytes()).hexdigest(),
              "commands": sorted(records, key=lambda r: r["log"])}
    receipt.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: result[k] for k in ("result", "scope", "local_modules_checked",
          "lane_modules_audited", "declarations_audited", "theorems_audited", "private_helpers_audited")}), flush=True)


if __name__ == "__main__":
    main()
