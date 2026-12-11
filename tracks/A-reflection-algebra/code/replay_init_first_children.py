#!/usr/bin/env python3
"""Rebuild and audit the literal p_init replay; this is not a Lean checker."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
LIMIT_SOURCE = ROOT / "lean/LogicUnity/Lanes/AstraA6/InitFirstLimit.lean"
REPLAY_SOURCE = HERE / "replay_init_first_children.cpp"
CASES = {1: (1_000_000, 962_319, 26_998, "limit"),
         2: (2_000_000, 2_000_000, 50_182, "M"),
         3: (2_000_000, 2_000_000, 52_074, "M"),
         4: (2_000_000, 2_000_000, 55_858, "M")}
WIDE = {2: "a1b98f84", 3: "ba4da19c", 4: "398dad1c", 5: "5b81b71c", 6: "14c86bdc"}
TERMINAL = ([(22767, 213), (22768, 213)]
            + [(i, 214) for i in range(22769, 22779)]
            + [(79249, 777), (79250, 777)]
            + [(i, 778) for i in range(79249, 79255)]
            + [(79321, 778), (79322, 778), (79321, 779), (79322, 779)])


def check_wide(binary, data):
    first_events = None
    for m, expected_hash in WIDE.items():
        text = subprocess.check_output([str(binary), str(data), str(m), "5000000", "--events"], text=True)
        endpoint, checksum, events = text.strip().splitlines()[-3:]
        n = (1 << m) - 2
        term = ",".join(str(a + b*n) for a, b in TERMINAL)
        result = (
            f"child {m} after 5000000 rows {79321+779*n} case M "
            f"window [{22777+214*n},{22778+214*n}) "
            f"[{term}]/12 completions 1242 last 4992469 fallback 0"
        )
        if endpoint != result or checksum != f"checksum {expected_hash}":
            raise AssertionError((endpoint, checksum))
        if first_events is None:
            first_events = events
        elif events != first_events:
            raise AssertionError(f"completion-move stream changed at E({m})")
        if sum(int(x.split(":")[1]) for x in events.split()[1:]) != 1242:
            raise AssertionError(f"completion count mismatch at E({m})")
        print(endpoint, checksum, flush=True)
    print("Every checked nontrivial-completion move and its multiplicity agree.", flush=True)


def check_completion_boundary(binary, data):
    result = subprocess.check_output(
        [str(binary), str(data), "2", "6460474", "--events", "--verify-slices"], text=True
    )
    before = next(line for line in result.splitlines() if line.startswith("child 2 after 6460473 "))
    after, checksum, events = result.strip().splitlines()[-3:]
    assert before.startswith("child 2 after 6460473 rows 81515 case M window [6,7) "), before
    assert after.startswith("child 2 after 6460474 rows 108574 case M window [81512,81513) "), after[:100]
    assert checksum == "checksum f4425ea1", checksum
    spans = "large completion 27059 links descending lo 54451 hi 81513 spans 54452:67 54520:66 54587:26926"
    assert spans in result.splitlines(), "large completion span check failed"
    assert events.split()[-1] == "6460474:1", events[-100:]
    print("E(2) completion at move 6,460,474: 27,059 rows inserted.")
    print("All generated slices matched literal rows; final digest f4425ea1.")
    print(spans)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--children", nargs="+", type=int, choices=tuple(CASES), default=[1, 2])
    mode.add_argument("--wide", action="store_true", help="compare events across E(2) through E(6)")
    mode.add_argument("--completion-boundary", action="store_true",
                      help="replay and verify the 27,059-row E(2) completion")
    parser.add_argument("--compiler", default="c++")
    args = parser.parse_args()
    raw = LIMIT_SOURCE.read_bytes()
    source = raw.decode().split("def firstInitLimit : Pat :=", 1)[1].split("private theorem", 1)[0]
    rows = []
    for body, step in re.findall(r"\(\[([\d,\s]+)\],\s*(\d+)\)", source):
        values = [int(x) for x in body.split(",")]
        rows.append(f"{len(values)} {int(step)} " + " ".join(map(str, values)))
    if len(rows) != 71:
        raise ValueError("expected the 71-row checked first limit")
    print("firstInitLimit Lean file SHA-256", hashlib.sha256(raw).hexdigest(), flush=True)
    with TemporaryDirectory(prefix="unity-init-replay-") as tmp:
        data, binary = Path(tmp) / "first.txt", Path(tmp) / "replay"
        data.write_text(f"{len(rows)}\n" + "\n".join(rows) + "\n", encoding="utf-8")
        subprocess.run([args.compiler, "-std=c++20", "-O3", "-Wall", "-Wextra",
                        str(REPLAY_SOURCE), "-o", str(binary)], check=True)
        if args.completion_boundary:
            check_completion_boundary(binary, data)
            return
        if args.wide:
            check_wide(binary, data)
            return
        for m in args.children:
            cap, moves, count, status = CASES[m]
            output = subprocess.check_output([str(binary), str(data), str(m), str(cap)], text=True)
            last, checksum = output.strip().splitlines()[-2:]
            if not last.startswith(f"child {m} after {moves} rows {count} case {status} "):
                raise AssertionError(last)
            if m == 1 and "[1,2) [0,1,2,26997,26998,26999]/3 completions 419 last 682226 fallback 0" not in last:
                raise AssertionError(last)
            if m == 1 and checksum != "checksum 7e17fef4":
                raise AssertionError(checksum)
            if m in (1, 2):
                control = {1: ("window [26934,26935)", "[26929,26930,26931,26997,26998,26999]/3"),
                           2: ("window [27458,27461)", "[27453,27454,27455,27456,27523,27524,27526,27527]/4")}
                before = next(x for x in output.splitlines() if f"child {m} after 686433 " in x)
                after = next(x for x in output.splitlines() if f"child {m} after 686434 " in x)
                if control[m][0] not in before or control[m][1] not in after:
                    raise AssertionError((before, after))
                print(f"child {m}: verified distinct copy control at move 686434")
            print(last, flush=True)


if __name__ == "__main__":
    main()
