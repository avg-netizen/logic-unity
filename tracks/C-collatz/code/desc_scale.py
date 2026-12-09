"""C-R04.  Does the sieve bound hold up?  DESC(k, J_k) for larger k, two solvers.

Tests conjecture LU-C-C1 against its registered falsifier: refutation sizes growing with an
exponent clearly below the survivors' over k = 12..24.  For each k the plain CNF of
desc_cnf.py is solved by CaDiCaL and by Kissat; reported are conflicts, and the ratio to
the number S_k of sieve survivors mod 2^k and to the sieve tree size N_k.
"""
from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import tempfile

import numpy as np

import desc_cnf as D


def brute_np(k):
    """(max dropping time, max value reached before dropping) for 2 <= n < 2^k, vectorized."""
    n = np.arange(2, 1 << k, dtype=np.int64)
    x = n.copy()
    alive = np.ones(len(n), dtype=bool)
    top = 0
    J = 0
    while alive.any():
        xs = x[alive]
        xs = np.where(xs & 1, (3 * xs + 1) >> 1, xs >> 1)
        x[alive] = xs
        J += 1
        top = max(top, int(xs.max()))
        idx = np.flatnonzero(alive)
        alive[idx[xs < n[idx]]] = False
    return J, max(top, (1 << k) - 1)


def solve(path, solver, timeout):
    cmd = ["cadical", "-t", str(timeout), path] if solver == "cadical" else ["kissat", "--time=%d" % timeout, path]
    r = subprocess.run(cmd, capture_output=True, text=True)
    status = {10: "SAT", 20: "UNSAT"}.get(r.returncode, "TIMEOUT")
    mo = re.search(r"^c conflicts:\s+(\d+)", r.stdout, re.M)
    mt = re.search(r"^c (?:total process time since initialization|process-time):\s+(?:\S+\s+)?([\d.]+)", r.stdout, re.M)
    return status, (int(mo.group(1)) if mo else None), (float(mt.group(1)) if mt else None)


def main(k_from=12, k_to=24, timeout=3000):
    S = D.survivors(k_to)
    N = {}
    acc = 2
    for k in range(1, k_to + 1):
        N[k] = acc                      # N_k = 1 + S_0 + ... + S_(k-1), S_0 = 1
        acc += S[k]
    rows = []
    for k in range(k_from, k_to + 1):
        J, top = brute_np(k)
        W = top.bit_length() + 1
        F = D.desc_cnf(k, J, W)
        with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as fh:
            fh.write(F.dimacs())
            path = fh.name
        row = {"k": k, "J": J, "W": W, "clauses": len(F.cl), "S_k": S[k], "N_k": N[k]}
        for solver in ("cadical", "kissat"):
            st, conf, t = solve(path, solver, timeout)
            row[solver] = {"status": st, "conflicts": conf, "seconds": t,
                           "conflicts_per_survivor": round(conf / S[k], 2) if conf else None}
        os.unlink(path)
        rows.append(row)
        print(row, file=sys.stderr, flush=True)
    json.dump({"what": "DESC(k, J_k): conflicts of two solvers against the sieve counts", "rows": rows}, sys.stdout, indent=1)
    print()


if __name__ == "__main__":
    main(*[int(x) for x in sys.argv[1:4]])
