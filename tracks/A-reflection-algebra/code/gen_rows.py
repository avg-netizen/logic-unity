"""A-R14.  Generator rows: six-entry rows of step 2, and a pattern of rank phi(2,0).

A row G(x, y, c, d) = (x, y, c, d, i, i+1)/2 is an embedding with two interleaved critical
chains x -> c -> i and y -> d -> i+1.  Rule (notes/A-R14.md, Lemma M''): as the LAST row of
a pattern it is transient, and M replaces it by a copy of rows c..d-1 in which x becomes c,
y becomes d and references >= c are shifted by i - c -- or the pattern is not copyable.

When row c is the continuation row C(x, y) of a unit and d is a limit row over c, the copy
starts with C(c, d): a NEW unit, at the node d, whose limit forest is a copy of the limit
forest that c had before d.  "The newest limit row gets a unit that contains everything the
unit had so far."

Class G-sequences: rows N, C, G such that
    WF     every G(x, y, c, d) has row c equal to C(x, y);
    GNEST  whenever a row at index i refers to a block -- N(b): rows b..i-1; C(., b): rows
           b..i-1; G(., ., c, d): rows c..d-1, and rows d..i-1 (the block of the row C(c, d)
           it will create) -- every G row inside that block has its own c >= the block start;
    X(s), the sequence with every G row expanded in place from left to right, is defined
           and is a unit forest.
Theorem R' (notes): for such s, Qi's rank of s is V(X(s)), the value of the unit forest.
Checked here: the class is closed under the rules and X commutes with each of them, on
every sequence up to a size bound.

The pattern  PHI2 = N(0) N(3) C(3,4) N(5) G(3,4,5,6) N(6)  is NOT in the class (its last
row's block starts inside the block of G), in the same way that p_ep violates NEST.  Its
fundamental sequence is in the class:  E(m) = N(0) N(3) C(3,4) [N(5) G(3,4,5,.)]^(2^m),
with ranks e_(w^w), e_(e_(w^w)), ... : towers of height 2^m.  The supremum is phi(2,0)
(kernel-checked: lean/LogicUnity/TrackA/Phi20Limit.lean).

Runs in a few seconds.
"""
from __future__ import annotations

import collections
import itertools
import json
import sys

import blp as B
import eps_ord as eo
import mixed as mx
import units as un


# ---- representation -------------------------------------------------------------------
def to_blp(s):
    rows, steps = [(0, 1, 2), (0, 1, 2, 3)], [1, 1]
    for i, r in enumerate(s, 3):
        if r[0] == "G":
            rows.append(r[1:] + (i, i + 1)); steps.append(2)
        elif r[0] == "C":
            rows.append((r[1], r[2], i, i + 1)); steps.append(1)
        elif r[1] == 0:
            rows.append((0, 1, 2, i, i + 1)); steps.append(2)
        else:
            rows.append((0, 1, 2, r[1], i, i + 1)); steps.append(3)
    return tuple(rows), tuple(steps)


def from_blp(p):
    rows, steps = p
    out = []
    for i, (r, l) in enumerate(zip(rows[2:], steps[2:]), 3):
        if r[-2:] != (i, i + 1):
            return None
        if r == (0, 1, 2, i, i + 1) and l == 2:
            out.append(("N", 0))
        elif len(r) == 6 and r[:3] == (0, 1, 2) and l == 3 and r[3] >= 3:
            out.append(("N", r[3]))
        elif len(r) == 4 and l == 1 and r[0] >= 3:
            out.append(("C", r[0], r[1]))
        elif len(r) == 6 and l == 2 and r[0] >= 3:
            out.append(("G",) + r[:4])
        else:
            return None
    return tuple(out)


def remap(row, f):
    return ("G",) + tuple(f(e) for e in row[1:]) if row[0] == "G" else mx.remap(row, f)


def refs(row):
    return row[1:] if row[0] != "N" else ((row[1],) if row[1] else ())


# ---- the rule, and expansion in place ---------------------------------------------------
def expand_last(prefix, g):
    """Rows that replace G = (x, y, c, d) placed after prefix; None if not copyable."""
    _, x, y, c, d = g
    i = len(prefix) + 3
    block = prefix[c - 3:d - 3]
    if any(x < e < c and e != y for r in block for e in refs(r)):
        return None
    f = lambda e: c if e == x else (d if e == y else (e + i - c if e >= c else e))
    return tuple(remap(r, f) for r in block)


def X(s):
    """Expand every G row in place, left to right (later references shifted)."""
    out, shift = [], []
    fmap = lambda e: e + sum(dl for (k, dl) in shift if e > k)
    for i, r in enumerate(s, 3):
        r2 = remap(r, fmap)
        if r2[0] == "G":
            ex = expand_last(tuple(out), r2)
            if ex is None:
                return None
            out.extend(ex); shift.append((i, len(ex) - 1))
        else:
            out.append(r2)
    return tuple(out)


def wf(s) -> bool:
    return all(s[r[3] - 3] == ("C", r[1], r[2]) for r in s if r[0] == "G")


def blocks(row, i):
    """Blocks a row at index i refers to: (start, end) pairs."""
    if row[0] == "N":
        return [(row[1], i - 1)] if row[1] else []
    if row[0] == "C":
        return [(row[2], i - 1)]
    return [(row[3], row[4] - 1), (row[4], i - 1)]     # the copied block; the block of the new C(c, d)


def gnest(s) -> bool:
    for i, r in enumerate(s, 3):
        for b, e in blocks(r, i):
            if any(s[k - 3][0] == "G" and s[k - 3][3] < b for k in range(b, e + 1)):
                return False
    return True


def in_class(s) -> bool:
    if s is None or not wf(s) or not gnest(s):
        return False
    x = X(s)
    return x is not None and un.parse(x) is not None


def rule_last_row(max_rows=7):
    """Lemma M'' against blp.py: every unit forest, every G row appended."""
    tested = transient = agree = dead = 0
    for n in range(3, max_rows + 1):
        for term in un.forests_of_size(n):
            seq = un.flatten(term)
            i = len(seq) + 3
            p = mx.to_blp(seq)
            for q4 in itertools.combinations(range(3, i), 4):
                q = (p[0] + (q4 + (i, i + 1),), p[1] + (2,))
                tested += 1
                if B.case(q) != "M":
                    dead += 1
                    continue
                transient += 1
                ex = expand_last(seq, ("G",) + q4)
                agree += ex is not None and from_blp(B.M(q)) == seq + ex
    return {"rows tested": tested, "transient": transient, "M equals the predicted copy": agree,
            "not copyable": dead}


# ---- Theorem R': closure and commutation -------------------------------------------------
def commutes(s, closure=True) -> str:
    """'ok' if the real operation at the last row commutes with X (and, with closure, its
    result is again in the class)."""
    member = in_class if closure else (lambda e: e is not None and X(e) is not None)
    p, xs = to_blp(s), X(s)
    st, c, last = mx.step(xs), B.case(p), s[-1]
    if last == ("N", 0):
        return "ok" if c == "successor" and member(s[:-1]) else "successor"
    if last[0] == "N":
        if c != "limit":
            return "limit type"
        for m in range(3):
            e = from_blp(B.E(p, m))
            if not member(e) or X(e) != st[1](m):
                return "limit"
        return "ok"
    if last[0] == "C":
        if st[0] == "del":
            return "ok" if c == "del" and member(s[:-1]) else "inert"
        e = from_blp(B.M(p)) if c == "M" else None
        return "ok" if member(e) and X(e) == st[1] else "continuation"
    e = from_blp(B.M(p)) if c == "M" else None
    return "ok" if member(e) and X(e) == xs else "generator"


def options(i):
    yield ("N", 0)
    for a in range(3, i):
        yield ("N", a)
    for x, y in itertools.combinations(range(3, i), 2):
        yield ("C", x, y)
    for q in itertools.combinations(range(3, i), 4):
        yield ("G",) + q


def sequences(max_rows, need_gnest):
    """Sequences with at least one G row: WF, X defined and a unit forest (prefix-closed)."""
    stack = [()]
    while stack:
        s = stack.pop()
        if any(r[0] == "G" for r in s):
            yield s
        if len(s) < max_rows:
            for r in options(len(s) + 3):
                t = s + (r,)
                if wf(t) and (gnest(t) or not need_gnest):
                    x = X(t)
                    if x is not None and un.parse(x) is not None:
                        stack.append(t)


def theorem_R_prime_facts(max_rows=9):
    res = collections.Counter(commutes(s) for s in sequences(max_rows, True))
    return {"sequences in the class (<= %d rows)" % max_rows: sum(res.values()),
            "closed and commuting": res["ok"],
            "failures": {k: v for k, v in res.items() if k != "ok"}}


def without_gnest(max_rows=8):
    res = collections.Counter(commutes(s, closure=False) for s in sequences(max_rows, False) if not gnest(s))
    return {"WF sequences violating GNEST (<= %d rows)" % max_rows: sum(res.values()),
            "where X does not commute with the last-row rule": {k: v for k, v in res.items() if k != "ok"}}


# ---- the pattern of rank phi(2,0) ---------------------------------------------------------
PHI2 = (("N", 0), ("N", 3), ("C", 3, 4), ("N", 5), ("G", 3, 4, 5, 6), ("N", 6))


def lam(j):
    """Limit forest after j pairs (Lean: Lam j)."""
    f = ()
    for _ in range(j):
        f = f + ((("unit", f),),)
    return f


def P(j):
    """The unit forest P j of the Lean file: root, child, unit with limit forest lam(j)."""
    return (((("child", (("unit", lam(j)),)),)),)


def phi2_facts(mmax=3):
    p = to_blp(PHI2)
    out = {"pattern": B.show(p), "is a blp": B.is_blp(p), "type": B.case(p),
           "in the class": in_class(PHI2), "terms": []}
    for m in range(mmax + 1):
        e = from_blp(B.E(p, m))
        want = PHI2[:3] + tuple(r for j in range(2 ** m) for r in (("N", 5), ("G", 3, 4, 5, 6 + 2 * j)))
        term = un.parse(X(e))
        out["terms"].append({"m": m, "E(m) is head + 2^m pairs": e == want, "in the class": in_class(e),
                             "rows after expansion": len(X(e)),
                             "expansion is the unit forest P(2^m)": term == P(2 ** m),
                             "rank": eo.show(un.V(term))})
    return out


# ---- above phi(2,0): pair limits in the middle (structure only; ranks are conjectural) -----
PSI2 = PHI2 + (("N", 5), ("G", 3, 4, 5, 9), ("N", 9))       # a second pair limit
PSI_W = PHI2 + (("N", 6),)                                   # a second limit row over the same pair


def above_phi2_facts(mmax=2):
    """What the fundamental sequences of the next two patterns are, by Qi's operations."""
    p2, pw = to_blp(PSI2), to_blp(PSI_W)
    head = PHI2[:3]
    e0 = to_blp(from_blp(B.E(p2, 0)))
    return {
        "PSI2": B.show(p2), "PSI2 is a blp of limit type": B.is_blp(p2) and B.case(p2) == "limit",
        "PSI2.E(m) = PHI2 + 2^m pairs": all(
            from_blp(B.E(p2, m)) == PHI2 + tuple(r for j in range(2 ** m) for r in (("N", 5), ("G", 3, 4, 5, 9 + 2 * j)))
            for m in range(mmax + 1)),
        "the generator row of PSI2.E(0) copies the first pair limit into the new unit":
            B.case(e0) == "M" and from_blp(B.M(e0)) == PHI2 + (("N", 5), ("C", 5, 9), ("N", 10), ("G", 5, 9, 10, 11), ("N", 11)),
        "PSI_W": B.show(pw), "PSI_W is a blp of limit type": B.is_blp(pw) and B.case(pw) == "limit",
        "PSI_W.E(m) = head + 2^m triples [limit row, generator row, pair-limit row]": all(
            from_blp(B.E(pw, m)) == head + tuple(r for j in range(2 ** m) for r in
                                                 (("N", 5), ("G", 3, 4, 5, 6 + 3 * j), ("N", 6 + 3 * j)))
            for m in range(mmax + 1)),
    }


if __name__ == "__main__":
    out = {"what": "generator rows (x, y, c, d, i, i+1)/2",
           "rule as last row (unit forests <= 7 rows)": rule_last_row(7),
           "Theorem R'": theorem_R_prime_facts(9),
           "GNEST is needed": without_gnest(8),
           "PHI2": phi2_facts(3),
           "above phi(2,0) (structure)": above_phi2_facts()}
    json.dump(out, sys.stdout, indent=1)
    print()
