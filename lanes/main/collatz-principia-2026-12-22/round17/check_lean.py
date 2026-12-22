#!/usr/bin/env python3
"""Replay the kernel proofs from a Lean environment with Mathlib available."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
COMMON = ["Balance", "Arithmetic"]
FIVE = ["FiveWindows", "FiveHistogram", "FiveData", "FivePrice", "FiveCap", "FiveSharp"]
VIEW = ["Reversals", "Scale", "Congruences", "Interval", "Visibility"]
COMPACT = ["Compact"]
TABLES = ["TableCheck", "Mixed", "Combined"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("group", nargs="?", choices=("five", "compact", "visibility", "tables", "all"),
                        default="five")
    parser.add_argument("--extra", type=Path,
                        help="compile one additional local client of the selected modules")
    args = parser.parse_args()
    modules = COMMON.copy()
    if args.group in ("five", "all"):
        modules.extend(FIVE)
    if args.group in ("compact", "all"):
        modules.extend(COMPACT)
    if args.group in ("visibility", "all"):
        modules.extend(VIEW)
    if args.group in ("tables", "all"):
        modules.extend(TABLES)
    files = [HERE / (m + ".lean") for m in modules]
    if args.extra is not None:
        files.append(args.extra.resolve())

    begin = time.perf_counter()
    subprocess.run(["lean", "--version"], check=True)
    with tempfile.TemporaryDirectory(prefix="ternary-check-") as out:
        env = os.environ.copy()
        env["LEAN_PATH"] = out + os.pathsep + env.get("LEAN_PATH", "")
        for f in files:
            start = time.perf_counter()
            print(f"Checking {f.name}", flush=True)
            cmd = ["lean", "-j1", "-s", "196608", "-R", str(f.parent),
                   "-o", str(Path(out) / (f.stem + ".olean")), str(f)]
            result = subprocess.run(cmd, env=env, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT)
            if result.stdout:
                print(result.stdout, end="", flush=True)
            if result.returncode or "sorryAx" in result.stdout or "ofReduceBool" in result.stdout:
                raise SystemExit(f"Kernel replay failed in {f.name}")
            print(f"Passed in {time.perf_counter()-start:.1f}s", flush=True)
    print(f"All {len(files)} files passed in {time.perf_counter()-begin:.1f}s.")


if __name__ == "__main__":
    main()
