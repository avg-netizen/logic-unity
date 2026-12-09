"""B-E1 driver.  Two measurements, both on CaDiCaL (a CDCL solver, so its UNSAT runs are
resolution refutations; conflicts are a rough proxy for refutation size, not a lower bound).

(1) Self lower-bound certification.  For a small unsatisfiable F find L(F) = least s with
    REF(F, s) satisfiable, then measure the cost of refuting REF(F, s) for s < L(F): the
    cost, to a resolution-based prover, of certifying "F has no resolution refutation with
    s derived clauses".  Compare with the cost of refuting F itself.

(2) Reflection.  Cost of refuting RFN(n, m, w, s) as the parameters grow.

Usage:  python3 run_ref.py [timeout_seconds]
"""
from __future__ import annotations

import json
import sys

from ref import CNF, cadical, chain, complete, parity_cycle, php, ref_formula, rfn_formula


def as_cnf(F, n):
    c = CNF()
    c.nv = n
    for cl in F:
        c.add(*cl)
    return c


def lower_bound_profile(name, F, n, s_max, timeout):
    base = cadical(as_cnf(F, n), timeout)
    rows = []
    L = None
    for s in range(1, s_max + 1):
        r = cadical(ref_formula(F, n, s), timeout)
        rows.append({"s": s, **r})
        print("  %-12s s=%2d %-7s conflicts=%s t=%s" % (name, s, r["status"], r["conflicts"], r["seconds"]),
              file=sys.stderr, flush=True)
        if r["status"] == "SAT":
            L = s
            break
        if r["status"] == "TIMEOUT":
            break
    return {
        "formula": name, "vars": n, "clauses": len(F),
        "conflicts_refuting_F_itself": base["conflicts"],
        "L_min_derived_lines": L,
        "profile": rows,
    }


def main():
    timeout = int(sys.argv[1]) if len(sys.argv) > 1 else 120
    out = {"timeout_seconds": timeout, "lower_bound_statements": [], "reflection": []}

    fams = [
        ("chain4",) + chain(4) + (6,),
        ("chain6",) + chain(6) + (8,),
        ("complete2",) + complete(2) + (5,),
        ("complete3",) + complete(3) + (9,),
        ("parity3",) + parity_cycle(3) + (10,),
        ("parity4",) + parity_cycle(4) + (12,),
        ("parity5",) + parity_cycle(5) + (14,),
        ("php2",) + php(2) + (14,),
    ]
    for name, F, n, smax in fams:
        out["lower_bound_statements"].append(lower_bound_profile(name, F, n, smax, timeout))

    for n, m, w, s in [(2, 2, 2, 2), (2, 3, 2, 3), (3, 3, 2, 3), (3, 4, 2, 4), (3, 4, 3, 4),
                       (3, 5, 3, 5), (4, 4, 3, 4), (4, 5, 3, 5), (4, 6, 3, 6), (5, 6, 3, 6)]:
        r = cadical(rfn_formula(n, m, w, s), timeout)
        print("  RFN n=%d m=%d w=%d s=%d %-7s conflicts=%s t=%s" % (n, m, w, s, r["status"], r["conflicts"], r["seconds"]),
              file=sys.stderr, flush=True)
        out["reflection"].append({"n": n, "m": m, "w": w, "s": s, **r})
        if r["status"] == "TIMEOUT":
            break

    json.dump(out, sys.stdout, indent=1)
    print()


if __name__ == "__main__":
    main()
