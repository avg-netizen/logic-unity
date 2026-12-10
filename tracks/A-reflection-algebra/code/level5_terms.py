"""A-R32.  The rules of RankFive.lean are Qi's operations on marker forests with a pending
copy.

lean/LogicUnity/TrackA/RankFive.lean defines steps5, M5, E5 on the terms U5: marker
forests (level4_terms.py) with one more marker, ("trc", init, kids) -- a marker whose
children are `kids` followed by one pending copy, Qi's row K(x, y, c, a) as the last child
of the marker a of its own unit, with no children of its own.  As a last row the pending
copy is replaced by a copy of the items that the node of the unit has before the unit:

    M5 (unit i (trc l k)) = unit i (tr l (child k i)).

This module mirrors the rules, translates patterns to terms and back, and compares with
blp.py on every pattern with such a row up to a size bound, and on the seven-row pattern
N(0) N(3) N(0) N(0) C(2,6) of LU-A-C11.

Terms: ("nil",) | ("child", i, k) | ("unit", i, l) | ("tr", l, k) | ("trc", l, k).
Runs in about ten seconds.
"""
from __future__ import annotations

import collections
import json
import sys

import base_rows as br
import blp as B
import level4 as L4
import relocate as R

NIL = ("nil",)


class OutOfClass(Exception):
    pass


def items_term(items):
    t = NIL
    for it in items:
        if it[0] == "copy":
            raise OutOfClass
        t = ("child", t, items_term(it[1])) if it[0] == "child" else ("unit", t, forest_term(it[1]))
    return t


def forest_term(forest):
    t = NIL
    for el in forest:
        if L4.is_marker(el):
            kids = el[1]
            if kids and kids[-1] == ("child", [("copy", el[2])]):
                t = ("trc", t, items_term(kids[:-1]))
            else:
                t = ("tr", t, items_term(kids))
        else:
            t = ("child", t, items_term(el))
    return t


def term_of(seq):
    """The term, or None if the sequence does not parse or has a pending copy elsewhere."""
    roots = L4.parse(seq)
    if roots is None:
        return None
    try:
        t = NIL
        for items in roots:
            t = ("child", t, items_term(items))
        return t
    except OutOfClass:
        return None


def has_trc(t):
    return t != NIL and (t[0] == "trc" or has_trc(t[1]) or has_trc(t[2]))


def pattern_of(term):
    rows = []

    def items(t, node, parent):
        if t == NIL:
            return
        items(t[1], node, parent)
        if t[0] == "child":
            rows.append(("N", node))
            items(t[2], len(rows) + 2, node)
        else:
            assert t[0] == "unit"
            rows.append(("C", parent, node))
            forest(t[2], len(rows) + 2, parent, node)

    def forest(t, c, x, y):
        if t == NIL:
            return
        forest(t[1], c, x, y)
        if t[0] == "child":
            rows.append(("N", c))
            items(t[2], len(rows) + 2, c)
        else:
            rows.append(("T", x, y, c))
            a = len(rows) + 2
            items(t[2], a, c)
            if t[0] == "trc":
                rows.append(("K", x, y, c, a))

    def top(t):
        if t == NIL:
            return
        top(t[1])
        rows.append(("N", 0))
        items(t[2], len(rows) + 2, 0)
    top(term)
    return tuple(rows)


# ---- the rules of RankFive.lean ---------------------------------------------------------
def rep(n, i, c, kind="child"):
    for _ in range(n):
        i = (kind, i, c)
    return i


def steps5(t):
    if t == NIL or t[0] == "trc":
        return 0
    if t[0] in ("child", "tr"):
        return steps5(t[2])
    i, l = t[1], t[2]
    if l == NIL or l[0] == "trc" or (l[0] == "tr" and l[2] == NIL):
        return steps5(i) + 1
    return steps5(l)


def M5(t):
    if t == NIL or t[0] == "trc":
        return t
    if t[0] in ("child", "tr"):
        return (t[0], t[1], M5(t[2]))
    i, l = t[1], t[2]
    if l == NIL:
        return ("child", i, i)
    if l[0] == "trc":
        return ("unit", i, ("tr", l[1], ("child", l[2], i)))
    if l[0] == "tr" and l[2] == NIL:
        return ("unit", i, ("child", l[1], i))
    return ("unit", i, M5(l))


def E5(m, t):
    if t == NIL or t[0] == "trc":
        return t
    if t[0] == "child":
        i, k = t[1], t[2]
        if k == NIL:
            return i
        if k[0] == "child" and k[2] == NIL:
            return rep(2 ** m, i, k[1])
        return ("child", i, E5(m, k))
    if t[0] == "tr":
        i, k = t[1], t[2]
        if k == NIL:
            return t
        if k[0] == "child" and k[2] == NIL:
            return rep(2 ** m, i, k[1], "tr")
        return ("tr", i, E5(m, k))
    i, l = t[1], t[2]
    if l == NIL or l[0] == "trc" or (l[0] == "tr" and l[2] == NIL):
        return t
    if l[0] == "child" and l[2] == NIL:
        return rep(2 ** m, i, l[1], "unit")
    return ("unit", i, E5(m, l))


def compare(s, mmax=2) -> str:
    t = term_of(s)
    if pattern_of(t) != s:
        return "round trip"
    p = L4.to_blp(s)
    c = B.case(p)
    n = steps5(t)
    if c == "successor":
        return "ok" if n == 0 and t[2] == NIL and pattern_of(t[1]) == s[:-1] else "successor"
    if c == "M":
        if n == 0:
            return "transient: type"
        return "ok" if pattern_of(M5(t)) == L4.from_blp(B.M(p)) else "transient: result"
    if c == "limit":
        if n != 0 or t[2] == NIL:
            return "limit: type"
        for m in range(mmax + 1):
            if pattern_of(E5(m, t)) != L4.from_blp(B.E(p, m)):
                return "limit: term %d" % m
        return "ok"
    return "other: " + c


def facts(max_rows=9):
    res = collections.Counter()
    bad = {}
    seen = other = 0
    for s in L4.patterns(max_rows, with_k=True):
        if not any(r[0] == "K" for r in s):
            continue
        seen += 1
        t = term_of(s)
        if t is None or not has_trc(t):
            other += 1
            continue
        tag = compare(s)
        res[tag] += 1
        if tag != "ok":
            bad.setdefault(tag, s)
    return {"patterns with a K row (<= %d rows)" % max_rows: seen,
            "of these, the K rows are last children of the marker of their unit (class of U5)":
                sum(res.values()),
            "rule on the term = operation on the pattern": res["ok"],
            "other shapes of pending copy (not covered by U5)": other,
            "failures": {k: n for k, n in res.items() if k != "ok"}}, bad


# ---- the seven-row pattern --------------------------------------------------------------
N0 = ("N", 0)
PEND = ("trc", NIL, NIL)


def place_after(roots, X):
    """roots, then a root whose child carries the items X."""
    return ("child", roots, ("child", NIL, X))


def gamma_facts(mmax=2):
    X = (N0, ("N", 3), N0, N0)                           # N(0) N(3) N(0) N(0), then C(2,6)
    end, k = br.chain_end(R.sigma_of(X))
    s = L4.from_blp(end)
    roots = term_of(X[:-1])
    gamma_unit = ("unit", NIL, ("child", PEND, NIL))
    out = {"transient steps": k,
           "the end pattern is the pattern of (roots, then place of gammaUnit)":
               s is not None and term_of(s) == place_after(roots, gamma_unit),
           "its case is limit": B.case(end) == "limit", "terms": []}
    for m in range(mmax + 1):
        e = L4.from_blp(B.E(end, m))
        want = place_after(roots, rep(2 ** m, NIL, PEND, "unit"))
        out["terms"].append({"m": m, "term m is the pattern of 2^m units with the pending marker":
                             e is not None and term_of(e) == want and pattern_of(want) == e,
                             "rule check on it": compare(e) if e is not None else None})
    return out


if __name__ == "__main__":
    out, bad = facts(int(sys.argv[1]) if len(sys.argv) > 1 else 9)
    json.dump({"what": "the rules of RankFive.lean against Qi's operations", "check": out,
               "first failures": {k: [list(r) for r in s] for k, s in bad.items()},
               "the seven-row pattern": gamma_facts()}, sys.stdout, indent=1)
