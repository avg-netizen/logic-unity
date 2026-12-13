#!/usr/bin/env python3
"""Compare the Lean and Python reach engines on structure-rich inputs."""
import argparse
from itertools import islice
import json
from pathlib import Path
import random
import shlex
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tracks/A-reflection-algebra/code"))
import i1_collapsing_supplier as py


def wire(x):
    if not x:
        return []
    head, *tail = x
    return [head.level, wire(head.argument), wire(tail)]


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--lean", default="lake env lean")
    cli.add_argument("--cases", type=int, default=96)
    cli.add_argument("--max-tower", type=int, default=8)
    cli.add_argument("--timeout", type=int, default=60)
    args = cli.parse_args()
    rnd = random.Random(213012)

    def term(lim, depth):
        if depth == 0 or rnd.random() < .23:
            return py.ZERO
        a = py.ZERO
        for _ in range(rnd.randrange(1, 4)):
            i = rnd.randrange(lim + 1)
            a = py.add(a, py.theta(i, term(i + 1, depth - 1)))
        return a

    # Relative return must translate both summands rather than
    # returning as soon as the first relative principal is handled.
    relative_sum = py.parse("t0(t1(t1(t1(0))+t1(t0(t0(t0(t1(t1(0))))))))")
    values = tuple(dict.fromkeys((*py.seed(), relative_sum,
                                 *(py.mu_approx(i) for i in range(args.max_tower + 1)),
                                 *islice(py.core_codes(), args.cases),
                                 *(term(0, 8) for _ in range(args.cases)))))
    # Compare immediate positives at and negatives above every cap, too.
    expected_caps = tuple(py.reach(x) for x in values)
    values = tuple(dict.fromkeys((*values, *expected_caps,
                                 *(py.add(c, py.ONE) for c in expected_caps))))
    slot = {x: i for i, x in enumerate(values)}
    pairset = {(i, slot[py.reach(x)]) for i, x in enumerate(values)
               if py.reach(x) in slot}
    pairset.update((i, slot[py.add(py.reach(x), py.ONE)])
                   for i, x in enumerate(values) if py.add(py.reach(x), py.ONE) in slot)
    pairset.update((rnd.randrange(len(values)), rnd.randrange(len(values)))
                   for _ in range(4 * len(values)))
    pairs = sorted(pairset)
    # Also verify the two invalid wire inputs never produce caps or row bits.
    invalid = [
        (py.Principal(0, (py.Principal(2, ()),)),),
        py.OMEGA_1,
    ]
    n = len(values)
    pairs.extend(((n, 0), (0, n), (n+1, n+1)))
    payload = {"values": list(map(wire, (*values, *invalid))), "pairs": pairs}
    r = subprocess.run(
        [*shlex.split(args.lean), "--run", "verification/i1/Dec13CollapsingReachRunner.lean"],
        input=json.dumps(payload), cwd=ROOT / "lean", text=True, capture_output=True, check=False, timeout=args.timeout,
    )
    if r.returncode != 0:
        raise RuntimeError(r.stdout + r.stderr)
    seen = json.loads(r.stdout)
    if len(seen["caps"]) != len(payload["values"]):
        raise AssertionError("incomplete Lean receipt")

    def check(ok, *details):
        if not ok:
            raise AssertionError(details)

    for i, x in enumerate(values):
        cap = py.reach(x)
        span = py.connection_span(x[0]) if len(x) == 1 else None
        check(seen["core"][i], "not core", py.render(x))
        check(seen["caps"][i] == wire(cap), "cap", i, py.render(x)[:260])
        check(seen["spans"][i] == (wire(span) if span is not None else None),
              "lambda", py.render(x), seen["spans"][i])
        check(seen["powers"][i] == wire(py.omega_power(x)), "omega power", py.render(x))
    check(seen["core"][n:] == [False, False], "invalid core accepted")
    check(seen["caps"][n:] == [None, None], "invalid cap returned")
    for obs, (i, k) in zip(seen["pairs"], pairs, strict=True):
        if i >= n or k >= n:
            check(obs["row"] is None, "invalid row tested")
            continue
        x, y = values[i], values[k]
        expected = {"lt": py.compare(x,y)<0, "sum": wire(py.add(x,y)), "row": py.row_one(x,y)}
        check(obs == expected, "pair", py.render(x), py.render(y), obs, expected)
    print(f"Matched {n} core codes and {len(pairs)-3} signed pairs; rejected both invalid inputs.")


if __name__ == "__main__":
    main()
