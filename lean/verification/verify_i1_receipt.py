#!/usr/bin/env python3
"""Check a successful I1 receipt against its source tree and archived command logs.

Historical receipts must be checked at the commit that recorded them: later
changes to the suite, audit inventory, or runner deliberately change their input
hashes. This integrity check does not replace running the Lean verifier.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import zipfile

import check_i1_lanes as gate

ROOT = Path(__file__).resolve().parents[2]


def verify(path: Path) -> dict[str, int]:
    receipt = json.loads(path.read_text())
    if receipt.get("result") != "passed":
        raise ValueError("The receipt does not report success")
    if receipt["allowed_axioms"] != ["propext", "Classical.choice", "Quot.sound"]:
        raise ValueError("Unexpected axiom allowlist")
    if not receipt.get("source_sha256") or not receipt.get("commands"):
        raise ValueError("Empty source or command inventory")
    scope = receipt.get("scope")
    if scope not in {"baseline", "lanes", "cumulative"}:
        raise ValueError("Unknown verification scope")
    baseline = json.loads(gate.BASELINE.read_text())
    modules = baseline["modules"] if scope == "baseline" else gate.lane_modules()
    if receipt.get("source_base") != baseline["source_base"] or receipt.get("lane_modules") != modules:
        raise ValueError("Lane inventory or source base differs")
    if gate.AUDIT.read_text() != gate.audit_source(modules):
        raise ValueError("Compiled-module audit does not match the selected inventory")
    imports = gate.core.lean_imports(gate.SUITE.read_text())
    if not set(modules) <= set(imports):
        raise ValueError("Cumulative suite omits lane modules")
    targets = modules if scope != "cumulative" else list(dict.fromkeys([*modules, *imports]))
    ordered, _ = gate.core.import_plan(targets, transfer=True)
    expected_sources = {str(p.relative_to(ROOT)) for p in gate.input_paths(ordered)}
    if set(receipt["source_sha256"]) != expected_sources:
        raise ValueError("Recorded source inventory differs from the complete import closure")
    if receipt.get("local_modules_checked") != len(ordered):
        raise ValueError("Recorded compilation-closure size differs")
    if receipt.get("suite_elaborated") != (scope == "cumulative"):
        raise ValueError("Suite elaboration metadata differs from scope")
    manifest = json.loads((gate.HERE / "lake-manifest.json").read_text())
    pins = {p["name"]: p["rev"] for p in manifest["packages"]}
    if receipt.get("dependency_revisions") != pins or receipt.get("mathlib_revision") != pins["mathlib"]:
        raise ValueError("Recorded dependency pins differ")
    toolchain = (gate.SOURCE / "lean-toolchain").read_text().strip()
    if receipt.get("toolchain") != toolchain:
        raise ValueError("Recorded Lean toolchain differs")
    overlay = json.loads((gate.HERE / "upstream/lineages-overlay.json").read_text())
    if (receipt.get("upstream_overlay_commit") != overlay["commit"] or
            receipt.get("upstream_overlay_files") != len(overlay["files"])):
        raise ValueError("Recorded upstream overlay differs")

    def locate(name: str) -> Path:
        p = (ROOT / name).resolve()
        if not p.is_relative_to(ROOT):
            raise ValueError(f"Path outside repository: {name}")
        return p

    def check(data: bytes, expected: str, name: str) -> None:
        if hashlib.sha256(data).hexdigest() != expected:
            raise ValueError(f"SHA256 mismatch: {name}")

    for name, expected in receipt["source_sha256"].items():
        check(locate(name).read_bytes(), expected, name)
    archive = locate(receipt["command_logs_archive"])
    check(archive.read_bytes(), receipt["command_logs_archive_sha256"], str(archive))
    transcript = locate(receipt["axiom_transcript"])
    check(transcript.read_bytes(), receipt["axiom_transcript_sha256"], str(transcript))
    summaries = re.findall(r"I1_LANE_AUDIT (\d+) (\d+) (\d+) (\d+)", transcript.read_text())
    fields = ("lane_modules_audited", "declarations_audited", "theorems_audited", "private_helpers_audited")
    if len(summaries) != 1 or list(map(int, summaries[0])) != [receipt.get(f) for f in fields]:
        raise ValueError("Axiom-audit summary differs from the receipt")
    lane_count, declarations, theorems, private = map(int, summaries[0])
    if lane_count != len(modules) or not (0 < theorems <= declarations and 0 <= private <= declarations):
        raise ValueError("Empty or inconsistent axiom-audit counts")
    with zipfile.ZipFile(archive) as bundle:
        names = [record["log"] for record in receipt["commands"]]
        if len(names) != len(set(names)) or sorted(bundle.namelist()) != sorted(names):
            raise ValueError("Command log inventory differs from receipt")
        for record in receipt["commands"]:
            if record["exit_code"] != 0:
                raise ValueError(f"Failed recorded command: {record['command']}")
            check(bundle.read(record["log"]), record["sha256"], record["log"])
        compiler = [r for r in receipt["commands"] if r["command"] == ["lean", "--version"]]
        audit_command = ["lake", "env", "lean", "i1/LaneAxiomAudit.lean"]
        audits = [r for r in receipt["commands"] if r["command"] == audit_command]
        if len(compiler) != 1 or len(audits) != 1:
            raise ValueError("Missing or repeated compiler/audit command")
        version = bundle.read(compiler[0]["log"]).decode().strip()
        expected_version = toolchain.split(":", 1)[1].removeprefix("v")
        if version != receipt.get("lean_version") or not version.startswith(f"Lean (version {expected_version},"):
            raise ValueError("Compiler output differs from the pinned version")
        if bundle.read(audits[0]["log"]) != transcript.read_bytes():
            raise ValueError("Separate axiom transcript differs from the archived audit command")
        suite_command = ["lake", "env", "lean", "i1/Dec12ResearchSuite.lean"]
        suites = [r for r in receipt["commands"] if r["command"] == suite_command]
        if len(suites) != (1 if scope == "cumulative" else 0):
            raise ValueError("Suite command does not match the selected scope")
        built = set()
        for record in receipt["commands"]:
            command = record["command"]
            if command[:3] == ["lake", "--quiet", "build"]:
                built.update(m.removeprefix("+") for m in command[3:])
            elif command[:4] == ["lake", "--quiet", "--no-build", "build"]:
                built.update(m.removeprefix("+") for m in command[4:])
        if built != set(ordered):
            raise ValueError("Build commands do not cover the exact local dependency closure")
    return {"source_hashes_checked": len(receipt["source_sha256"]),
            "command_logs_checked": len(receipt["commands"])}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipt", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.receipt)))
