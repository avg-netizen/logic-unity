"""C-R03.  Is the sieve a proof?  Cost of closing each sieve leaf of DESC(k, J).

The residue sieve splits on the low bits of n, least significant first, and stops at a
class as soon as its parity vector certifies descent (3^a < 2^j for a odd steps among the
first j) for every n < 2^k in the class, or when all k bits are fixed.  Its leaves form a
prefix code; their number is N_k = 1 + S_0 + ... + S_(k-1), S_j the survivors at depth j.

For each leaf this script fixes the corresponding low bits of n in the CNF of desc_cnf.py
and asks (a) does unit propagation alone refute it, and (b) how many conflicts a fresh
CDCL solver needs.  If every leaf closes cheaply, the sieve tree with these sub-refutations
is an explicit resolution refutation of size about N_k times the leaf cost.
"""
from __future__ import annotations

import json
import sys

from pysat.solvers import Cadical153

import desc_cnf as D


def leaves(k: int, J: int):
    """Sieve leaves as (depth j, residue r).  A class is closed at depth j when every n in
    it with 2 <= n < 2^k drops below itself within min(j, J) steps along the common parity
    prefix; classes are split otherwise, down to depth k."""
    out = []
    stack = [(0, 0)]
    while stack:
        j, r = stack.pop()
        closed = False
        if j > 0:
            # the first j parities are common to the class; check descent within j steps
            closed = True
            for n in range(r, 1 << k, 1 << j):
                if n < 2:
                    continue
                x, ok = n, False
                for _ in range(j):
                    x = D.T(x)
                    if x < n:
                        ok = True
                        break
                if not ok:
                    closed = False
                    break
        if closed or j == k:
            out.append((j, r))
        else:
            stack.append((j + 1, r))
            stack.append((j + 1, r + (1 << j)))
    return out


def leaf_costs(k: int):
    J, top = D.brute(k)
    W = top.bit_length() + 1
    F = D.desc_cnf(k, J, W)
    clauses = [list(c) for c in F.cl]
    nbit = lambda i: 2 + i          # variable of bit i of n (variable 1 is the constant false)
    L = leaves(k, J)
    rows = []
    for j, r in L:
        assum = [nbit(i) if (r >> i) & 1 else -nbit(i) for i in range(j)]
        with Cadical153(bootstrap_with=clauses) as S:
            up_ok, _ = S.propagate(assumptions=assum)
            sat = S.solve(assumptions=assum)
            conf = S.accum_stats()["conflicts"]
        # classes {0}, {1} (n < 2 only) are excluded by the clause n >= 2 and are trivially closed
        rows.append((j, r, (not up_ok), sat, conf))
    return J, W, len(clauses), rows


def main(kmax: int = 12):
    S = D.survivors(kmax)
    out = []
    for k in range(4, kmax + 1):
        J, W, ncl, rows = leaf_costs(k)
        assert not any(sat for (_, _, _, sat, _) in rows), "a sieve leaf is satisfiable"
        n_leaves = len(rows)
        formula = 1 + 1 + sum(S[j] for j in range(1, k))        # N_k = 1 + S_0 + ... + S_(k-1), S_0 = 1
        conf = [c for (_, _, _, _, c) in rows]
        by_depth = {}
        for j, r, up, sat, c in rows:
            d = by_depth.setdefault(j, [0, 0, 0])
            d[0] += 1
            d[1] += c
            d[2] = max(d[2], c)
        out.append({
            "k": k, "J": J, "W": W, "clauses": ncl,
            "leaves": n_leaves, "N_k_formula": formula,
            "leaves_closed_by_unit_propagation": sum(1 for (_, _, up, _, _) in rows if up),
            "total_conflicts_over_leaves": sum(conf), "max_conflicts_at_a_leaf": max(conf),
            "mean_conflicts_per_leaf": round(sum(conf) / n_leaves, 2),
            "by_depth (count, total conflicts, max)": by_depth,
        })
        print({key: out[-1][key] for key in ("k", "leaves", "N_k_formula", "leaves_closed_by_unit_propagation",
                                              "total_conflicts_over_leaves", "max_conflicts_at_a_leaf")},
              file=sys.stderr, flush=True)
    json.dump({"what": "cost of closing each sieve leaf of DESC(k, exact J)", "rows": out}, sys.stdout, indent=1)
    print()


if __name__ == "__main__":
    main(*[int(x) for x in sys.argv[1:2]])
