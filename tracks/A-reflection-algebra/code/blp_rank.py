"""A-R07.  Qi's rank r(p) (Definition 4.10) with canonical patterns recognized.

The recursion of blp_census.ordinal re-derives the rank of a canonical pattern p_g by
running nested limits, which is what exhausts the budget.  Here a pattern that is literally
canonical (equal to blp_of(ps(g)) for an ordinal g < epsilon_0) is given the value g at
once -- justified by round 3 (r(p_g) = g) -- and only non-canonical patterns are unfolded.
Limits are still inferred from finitely many terms E(0..mmax), so a value returned for a
limit-type non-canonical pattern is an inference, flagged as such.
"""
from __future__ import annotations

import sys

import blp as B
import qi_patterns as qp
import r1
from r1 import ONE, ZERO, add, power
from blp_census import Unknown, infer

sys.setrecursionlimit(20000)


def decode_canonical(p):
    """If p = blp_of(ps(g)) for some g < epsilon_0 return g, else None."""
    rows, steps = p
    if rows[:2] != ((0, 1, 2), (0, 1, 2, 3)):
        return None
    seq = []
    for i, (s, l) in enumerate(zip(rows[2:], steps[2:]), 1):
        if s == (0, 1, 2, i + 2, i + 3) and l == 2:
            seq.append(0)
        elif len(s) == 6 and s[:3] == (0, 1, 2) and s[4:] == (i + 2, i + 3) and l == 3 and 3 <= s[3] < i + 2:
            seq.append(s[3] - 2)
        else:
            return None
    # forest -> ordinal
    kids = {0: []}
    for i, u in enumerate(seq, 1):
        kids[i] = []
        if u not in kids:
            return None
        kids[u].append(i)

    def ordinal_of(children):
        out = ZERO
        for c in children:
            out = add(out, power(ordinal_of(kids[c])))
        return out

    g = ordinal_of(kids[0])
    return g if qp.ps(g) == tuple(seq) else None


def rank(p, budget, memo, flags, depth=0, mmax=3):
    chain = []
    while True:
        if p in memo:
            v = memo[p]
            break
        g = decode_canonical(p)
        if g is not None:
            v = g
            chain.append(p)
            break
        budget[0] -= 1
        if budget[0] < 0 or depth > 300:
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
            v = add(rank(B.delete(p), budget, memo, flags, depth + 1, mmax), ONE)
            break
        else:
            seq = [rank(B.E(p, m), budget, memo, flags, depth + 1, mmax) for m in range(mmax + 1)]
            flags.append(("limit inferred", B.show(p), [r1.show(s) for s in seq]))
            v = infer(seq)
            break
    for q in chain:
        memo[q] = v
    return v
