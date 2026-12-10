"""A-R30.  The rules of RankFour.lean are Qi's operations on marker forests.

lean/LogicUnity/TrackA/RankFour.lean defines steps4, M4, E4 on the terms U4 (unit forests in
which a transfer marker carries children) and proves that Qi's rank recursion over them
gives the valuation (theorem_J4).  This module mirrors the three definitions, translates
patterns (rows N, C, T, and N(a) with a a transfer row; no K rows) to terms and back, and
compares with the general implementation blp.py on every such pattern in which a marker
has a child, up to a size bound.

Terms: ("nil",) | ("child", init, kids) | ("unit", init, lam) | ("tr", init, kids).
Runs in a few seconds.
"""
from __future__ import annotations

import collections
import json
import sys

import blp as B
import level4 as L4

NIL = ("nil",)


def items_term(items):
    t = NIL
    for it in items:
        assert it[0] != "copy"
        t = ("child", t, items_term(it[1])) if it[0] == "child" else ("unit", t, forest_term(it[1]))
    return t


def forest_term(forest):
    t = NIL
    for el in forest:
        t = ("tr", t, items_term(el[1])) if L4.is_marker(el) else ("child", t, items_term(el))
    return t


def term_of(seq):
    roots = L4.parse(seq)
    if roots is None:
        return None
    t = NIL
    for items in roots:
        t = ("child", t, items_term(items))
    return t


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
            assert t[0] == "tr"
            rows.append(("T", x, y, c))
            items(t[2], len(rows) + 2, c)       # the children of the marker

    def top(t):
        if t == NIL:
            return
        top(t[1])
        rows.append(("N", 0))
        items(t[2], len(rows) + 2, 0)
    top(term)
    return tuple(rows)


# ---- the rules of RankFour.lean ---------------------------------------------------------
def rep(n, i, c, kind="child"):
    for _ in range(n):
        i = (kind, i, c)
    return i


def steps4(t):
    if t == NIL:
        return 0
    if t[0] in ("child", "tr"):
        return steps4(t[2])
    i, l = t[1], t[2]
    if l == NIL or (l[0] == "tr" and l[2] == NIL):
        return steps4(i) + 1
    return steps4(l)


def M4(t):
    if t == NIL:
        return NIL
    if t[0] in ("child", "tr"):
        return (t[0], t[1], M4(t[2]))
    i, l = t[1], t[2]
    if l == NIL:
        return ("child", i, i)
    if l[0] == "tr" and l[2] == NIL:
        return ("unit", i, ("child", l[1], i))
    return ("unit", i, M4(l))


def E4(m, t):
    if t == NIL:
        return NIL
    if t[0] == "child":
        i, k = t[1], t[2]
        if k == NIL:
            return i
        if k[0] == "child" and k[2] == NIL:
            return rep(2 ** m, i, k[1])
        return ("child", i, E4(m, k))
    if t[0] == "tr":
        i, k = t[1], t[2]
        if k == NIL:
            return t
        if k[0] == "child" and k[2] == NIL:
            return rep(2 ** m, i, k[1], "tr")
        return ("tr", i, E4(m, k))
    i, l = t[1], t[2]
    if l == NIL:
        return t
    if l[0] == "child" and l[2] == NIL:
        return rep(2 ** m, i, l[1], "unit")
    if l[0] == "tr" and l[2] == NIL:
        return t
    return ("unit", i, E4(m, l))


def compare(s, mmax=2) -> str:
    t = term_of(s)
    if pattern_of(t) != s:
        return "round trip"
    p = L4.to_blp(s)
    c = B.case(p)
    n = steps4(t)
    if c == "successor":
        return "ok" if n == 0 and t[2] == NIL and pattern_of(t[1]) == s[:-1] else "successor"
    if c == "M":
        if n == 0:
            return "transient: type"
        return "ok" if pattern_of(M4(t)) == L4.from_blp(B.M(p)) else "transient: result"
    if c == "limit":
        if n != 0 or t[2] == NIL:
            return "limit: type"
        for m in range(mmax + 1):
            if pattern_of(E4(m, t)) != L4.from_blp(B.E(p, m)):
                return "limit: term %d" % m
        return "ok"
    return "other: " + c


def facts(max_rows=9):
    res = collections.Counter()
    bad = {}
    for s in L4.patterns(max_rows, with_k=False):
        tag = compare(s)
        res[tag] += 1
        if tag != "ok":
            bad.setdefault(tag, s)
    return {"patterns in which a marker has a child (<= %d rows)" % max_rows: sum(res.values()),
            "rule on the term = operation on the pattern": res["ok"],
            "failures": {k: n for k, n in res.items() if k != "ok"}}, bad


# ---- the named terms of MarkerValues.lean ------------------------------------------------
LEAF = ("child", NIL, NIL)
MARKER_LEAF = ("unit", NIL, ("tr", NIL, LEAF))


def place(X):
    return ("child", NIL, ("child", NIL, X))


def gam_term(n):
    t = MARKER_LEAF
    for _ in range(n):
        t = ("unit", NIL, ("tr", NIL, ("child", NIL, t)))
    return t


def named_terms_check():
    N0 = ("N", 0)
    base = L4.THETA_OMEGA
    return {
        "place4 markerLeaf is the term of Theta_omega": term_of(base) == place(MARKER_LEAF),
        "place4 omegaOmega is the term of ... N(6) N(5)":
            term_of(base + (("N", 5),)) == place(("unit", NIL, ("child", ("tr", NIL, LEAF), NIL))),
        "place4 omegaSucc is the term of ... N(6) T(3,4,5) N(5)":
            term_of(base + (("T", 3, 4, 5), ("N", 5)))
            == place(("unit", NIL, ("child", ("tr", ("tr", NIL, LEAF), NIL), NIL))),
        "place4 (gamTerm n) is the term of tower n+1, n <= 3":
            all(term_of(L4.tower(n + 1)) == place(gam_term(n)) for n in range(4)),
    }


# ---- placement (MarkerRange.lean: Wf, WfF, Kids, Top4) ---------------------------------------
import functools


@functools.lru_cache(maxsize=None)
def terms(kind, n):
    """All terms with n rows: 'wf' (items below the roots), 'wff' (limit forest), 'kids'
    (children only: the items of a root or of a marker), 'top' (whole pattern)."""
    if n == 0:
        return (NIL,)
    out = []
    for a in range(n):
        b = n - 1 - a
        if kind == "wf":
            out += [("child", i, k) for i in terms("wf", a) for k in terms("wf", b)]
            out += [("unit", i, l) for i in terms("wf", a) for l in terms("wff", b)]
        elif kind == "wff":
            out += [("child", l, k) for l in terms("wff", a) for k in terms("wf", b)]
            out += [("tr", l, k) for l in terms("wff", a) for k in terms("kids", b)]
        elif kind == "kids":
            out += [("child", i, k) for i in terms("kids", a) for k in terms("wf", b)]
        else:
            out += [("child", i, k) for i in terms("top", a) for k in terms("kids", b)]
    return tuple(out)


def all_sequences(n):
    """All sequences of exactly n rows N, C, T (no K rows) that parse."""
    level = [()]
    for _ in range(n):
        level = [s + (r,) for s in level for r in L4.options(len(s) + 3)
                 if r[0] != "K" and L4.parse(s + (r,)) is not None]
    return level


def placement_facts(max_rows=7):
    """Top4 terms with n rows <-> sequences of n rows that parse, one to one."""
    out = []
    for n in range(max_rows + 1):
        tops = terms("top", n)
        seqs = all_sequences(n)
        back = sum(1 for t in tops
                   if L4.parse(pattern_of(t)) is not None and term_of(pattern_of(t)) == t)
        fwd = set(term_of(q) for q in seqs)
        out.append({"rows": n, "Top4 terms": len(tops), "sequences that parse": len(seqs),
                    "Top4 terms whose pattern parses back to them": back,
                    "terms of sequences": len(fwd),
                    "every term of a sequence is Top4": fwd <= set(tops)})
    return out


if __name__ == "__main__":
    out, bad = facts(int(sys.argv[1]) if len(sys.argv) > 1 else 9)
    json.dump({"what": "the rules of RankFour.lean against Qi's operations", "check": out,
               "first failures": {k: [list(r) for r in s] for k, s in bad.items()},
               "named terms": named_terms_check(), "placement": placement_facts()},
              sys.stdout, indent=1)
