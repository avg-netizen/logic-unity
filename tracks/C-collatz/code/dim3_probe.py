"""C-R13.  A numerical probe for LU-C-Q5': is there a real matrix interpretation of
dimension 3 that orients all eleven rules weakly and some rule strictly?

Unknowns: the seven 4x4 matrices (rows 0..2; the last row is (0,0,0,1)), entries in [0, 4],
first diagonal entries >= 1.  Constraints: for each rule, lhs - rhs >= 0 entrywise.
Objective: maximize the sum over the rules of the top-right entry of lhs - rhs (the total
strictness; each summand is >= 0 on the feasible set).  Local search (SLSQP) from random
starting points, for a fixed time.

This is a probe, not evidence of non-existence: a local method that finds nothing proves
nothing.  A positive result would have to be confirmed exactly (it would give a
termination proof of the full system by a matrix interpretation).  Run: python3
dim3_probe.py [seconds] [seed].
"""
from __future__ import annotations

import json
import sys
import time

import numpy as np
from scipy.optimize import minimize

SYMS = ["0", "1", "2", "f", "t", "<", ">"]
RULES = [("f>", ">"), ("t>", "2>"), ("f0", "0f"), ("f1", "0t"), ("f2", "1f"), ("t0", "1t"),
         ("t1", "2f"), ("t2", "2t"), ("<0", "<t"), ("<1", "<ff"), ("<2", "<ft")]
BOTTOM = np.array([[0.0, 0.0, 0.0, 1.0]])


def mats(x):
    out = {}
    for k, s in enumerate(SYMS):
        out[s] = np.vstack([x[12 * k:12 * k + 12].reshape(3, 4), BOTTOM])
    return out


def word(m, w):
    r = np.eye(4)
    for ch in w:
        r = r @ m[ch]
    return r


def diffs(x):
    m = mats(x)
    return [word(m, l) - word(m, r) for l, r in RULES]


def constraints(x):
    return np.concatenate([d[:3].ravel() for d in diffs(x)])


def objective(x):
    return -sum(d[0, 3] for d in diffs(x))


def probe(seconds=12.0, seed=0):
    rng = np.random.default_rng(seed)
    bounds = []
    for _ in SYMS:
        for i in range(3):
            for j in range(4):
                bounds.append((1.0, 4.0) if (i, j) == (0, 0) else (0.0, 4.0))
    t0 = time.time()
    best = {"total strictness": 0.0, "worst constraint": None}
    runs = feasible = 0
    while time.time() - t0 < seconds:
        # start near a weakly orienting point: all matrices the identity (every rule an
        # equality), perturbed; purely random starts did not reach the feasible set
        x0 = np.concatenate([np.eye(4)[:3].ravel() for _ in SYMS])
        x0 = np.clip(x0 + rng.uniform(0.0, 0.3, size=x0.size) * (runs > 0),
                     [lo for lo, _ in bounds], [hi for _, hi in bounds])
        res = minimize(objective, x0, method="SLSQP", bounds=bounds,
                       constraints=[{"type": "ineq", "fun": constraints}],
                       options={"maxiter": 120, "ftol": 1e-10})
        runs += 1
        worst = float(constraints(res.x).min())
        if worst > -1e-7:
            feasible += 1
            val = float(-objective(res.x))
            if val > best["total strictness"]:
                best = {"total strictness": val, "worst constraint": worst}
    return {"seconds": round(time.time() - t0, 1), "starting points": runs,
            "runs ending feasible (tolerance 1e-7)": feasible, "best": best}


if __name__ == "__main__":
    secs = float(sys.argv[1]) if len(sys.argv) > 1 else 12.0
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    json.dump({"what": "local search for a strict real interpretation of dimension 3",
               "result": probe(secs, seed)}, sys.stdout, indent=1)
    print()
