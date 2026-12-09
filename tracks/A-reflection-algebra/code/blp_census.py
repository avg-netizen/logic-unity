"""A-R05.  What does Qi's recursion (Definition 2.24) do on general patterns?

For a pattern p the recursion for f(p, m) takes one of five branches according to the last
row: zero / delete the last row / successor type / limit type / replace p by p.M.  Reading
"successor" as +1 and "limit" as the limit of the patterns p.E(m), the recursion would
assign p an ordinal o(p); on the canonical patterns p_g this gives o(p_g) = g (round 3).

This script (1) confirms that on canonical patterns, with limits inferred from
E(0), ..., E(3); (2) runs the recursion on every pattern of small length with a step
budget and reports what happens; (3) follows the chain p, p.M, p.M.M, ... for a four-row
pattern on which the chain does not stop within any feasible budget.
"""
from __future__ import annotations

import collections
import itertools
import json
import sys

import blp as B
import qi_patterns as qp
import r1
from r1 import ONE, ZERO, add, power

sys.setrecursionlimit(10000)


class Unknown(Exception):
    pass


def infer(seq):
    """The limit lam with lam[2^m] = seq[m] in Qi's fundamental sequences (Def. 3.11)."""
    if any(not s for s in seq):
        raise Unknown("zero in a limit sequence")
    pre, last = [s[:-1] for s in seq], [s[-1] for s in seq]
    if len(set(pre)) == 1:
        beta = pre[0]
        gam, c = [l[0] for l in last], [l[1] for l in last]
        if len(set(gam)) == 1 and all(c[m] - c[0] == 2 ** m - 1 for m in range(len(seq))):
            k = c[0] - 1
            return add(beta + (((gam[0], k),) if k else ()), power(add(gam[0], ONE)))
        if all(x == 1 for x in c) and all(a < b for a, b in zip(gam, gam[1:])):
            return add(beta, power(infer(gam)))
    raise Unknown("unrecognized limit sequence")


def ordinal(p, budget, memo, depth=0, mmax=3):
    chain = []
    while True:
        if p in memo:
            v = memo[p]
            break
        budget[0] -= 1
        if budget[0] < 0 or depth > 400:
            raise Unknown("budget")
        c = B.case(p)
        chain.append(p)
        if c == "zero":
            v = ZERO
            break
        if c == "del":
            p = B.delete(p)
        elif c == "M":
            p = B.M(p)
        elif c == "successor":
            v = add(ordinal(B.delete(p), budget, memo, depth + 1, mmax), ONE)
            break
        else:
            v = infer([ordinal(B.E(p, m), budget, memo, depth + 1, mmax) for m in range(mmax + 1)])
            break
    for q in chain:
        memo[q] = v
    return v


def all_blps(n):
    def rows_for(i):
        out = []
        for k in range(1, i + 1):
            for pre in itertools.combinations(range(i), k):
                s = pre + (i, i + 1)
                L = len(s)
                if L % 2 == 1:
                    out.append((s, (L - 1) // 2))
                elif L == 4:
                    out.append((s, 1))
                else:
                    out += [(s, L // 2), (s, L // 2 - 1)]
        return out

    def rec(i, rows, steps):
        if i > n:
            yield tuple(rows), tuple(steps)
            return
        for s, l in rows_for(i):
            yield from rec(i + 1, rows + [s], steps + [l])

    yield from rec(3, [(0, 1, 2), (0, 1, 2, 3)], [1, 1])


def census(n, budget_steps):
    memo = {}
    res, fails, ex = collections.Counter(), collections.Counter(), {}
    total = 0
    for p in all_blps(n):
        assert B.is_blp(p)
        total += 1
        try:
            v = ordinal(p, [budget_steps], memo)
            res[r1.show(v)] += 1
            ex.setdefault(r1.show(v), B.show(p))
        except Unknown as e:
            fails[str(e)] += 1
            ex.setdefault("FAIL " + str(e), B.show(p))
    return {"length": n, "patterns": total, "resolved": dict(res), "unresolved": dict(fails), "examples": ex}


def m_chain(p, steps):
    """Lengths of p, p.M, p.M.M, ... while the M branch applies."""
    out = []
    for _ in range(steps):
        out.append(B.length(p))
        if B.case(p) != "M":
            out.append(B.case(p))
            break
        p = B.M(p)
    return out


STUBBORN = B.parse([0, 1, 2, -1, 0, 1, 2, 3, -1, 2, 3, 4, -1, 2, 4, 5, -1])


def main(budget_steps: int = 400, lengths=(3, 4)):
    memo = {}
    canon_bad, canon_ok, canon_budget = [], 0, 0
    for g in r1.universe(5):
        if not g:
            continue
        try:
            if ordinal(qp.blp_of(qp.ps(g)), [2 * 10 ** 5], memo) == g:
                canon_ok += 1
            else:
                canon_bad.append(r1.show(g))
        except Unknown:
            canon_budget += 1
    out = {
        "what": "Qi's recursion on general patterns",
        "canonical_patterns_recovered": canon_ok,
        "canonical_patterns_out_of_budget": canon_budget,
        "canonical_mismatches": canon_bad,
        "census": [census(n, budget_steps) for n in lengths],
        "stubborn_pattern": B.show(STUBBORN),
        "stubborn_M_chain_lengths": m_chain(STUBBORN, 75),
    }
    json.dump(out, sys.stdout, indent=1)
    print()


if __name__ == "__main__":
    main(*[int(x) for x in sys.argv[1:2]])
