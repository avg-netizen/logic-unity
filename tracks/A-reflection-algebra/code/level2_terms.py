"""A-R19.  The level-two rules on terms are Qi's operations on placed patterns (check).

lean/LogicUnity/TrackA/RankTwo.lean defines, on the terms U2, the transient step M2, the
fundamental sequence E2 and the count steps2, and proves that Qi's rank recursion over
these rules gives the valuation t2 (theorem_J2).  This module is the link to patterns: it
mirrors those three definitions in Python, translates placed patterns to terms and back,
and compares, for every placed pattern up to a size bound, the rule on the term with the
operation of the general implementation (blp.py) on the pattern:

    type of the last row   successor  <->  the term is  child i nil  (no transient step)
                           transient  <->  steps2 > 0,  and  M (pattern) = pattern of M2 (term)
                           limit      <->  otherwise,   and  E(m) (pattern) = pattern of E2 m (term)

Terms: ("nil",) | ("child", init, kids) | ("unit", init, lam) | ("gen", init, pre, post).
Runs in a few seconds.
"""
from __future__ import annotations

import collections
import json
import sys

import blp as B
import gen_rows as gr
import level2 as L2

NIL = ("nil",)


# ---- patterns <-> terms ----------------------------------------------------------------------
def items_term(items):
    t = NIL
    for it in items:
        if it[0] == "child":
            t = ("child", t, items_term(it[1]))
        elif it[0] == "unit":
            t = ("unit", t, forest_term(it[1]))
        else:
            raise ValueError("generator row outside a limit forest")
    return t


def forest_term(roots):
    t = NIL
    for items in roots:
        k = next((j for j, it in enumerate(items) if it[0] == "gen"), None)
        if k is None:
            t = ("child", t, items_term(items))
        else:
            t = ("gen", t, items_term(items[:k]), items_term(items[k + 1:]))
    return t


def term_of(seq):
    roots = L2.parse(seq)
    if roots is None:
        return None
    t = NIL
    for items in roots:
        t = ("child", t, items_term(items))
    return t


def pattern_of(term):
    """The row sequence of a term read as the list of roots of a pattern."""
    rows = []

    def items(t, node, parent):
        if t == NIL:
            return
        if t[0] == "child":
            items(t[1], node, parent)
            rows.append(("N", node))
            items(t[2], len(rows) + 2, node)
        elif t[0] == "unit":
            items(t[1], node, parent)
            rows.append(("C", parent, node))
            forest(t[2], len(rows) + 2, parent, node)
        else:
            raise ValueError("generator row outside a limit forest")

    def forest(t, c, x, y):
        if t == NIL:
            return
        forest(t[1], c, x, y)
        rows.append(("N", c))
        d = len(rows) + 2
        if t[0] == "child":
            items(t[2], d, c)
        elif t[0] == "gen":
            items(t[2], d, c)
            rows.append(("G", x, y, c, d))
            items(t[3], d, c)
        else:
            raise ValueError("a unit directly in a limit forest")

    def top(t):
        if t == NIL:
            return
        assert t[0] == "child"
        top(t[1])
        rows.append(("N", 0))
        items(t[2], len(rows) + 2, 0)
    top(term)
    return tuple(rows)


# ---- the rules, as in RankTwo.lean -------------------------------------------------------------
def steps2(t):
    if t == NIL:
        return 0
    if t[0] == "child":
        return steps2(t[2])
    if t[0] == "unit":
        return steps2(t[1]) + 1 if t[2] == NIL else steps2(t[2])
    i, p, q = t[1], t[2], t[3]
    if q == NIL:
        return (steps2(p) + 1 if i == NIL else steps2(i)) + 1
    return steps2(q)


def M2(t):
    if t == NIL:
        return NIL
    if t[0] == "child":
        return ("child", t[1], M2(t[2]))
    if t[0] == "unit":
        return ("child", t[1], t[1]) if t[2] == NIL else ("unit", t[1], M2(t[2]))
    i, p, q = t[1], t[2], t[3]
    return ("child", i, ("unit", p, i)) if q == NIL else ("gen", i, p, M2(q))


def leaf_last(k):
    return k[0] == "child" and k[2] == NIL


def E2(m, t):
    if t == NIL:
        return NIL
    if t[0] == "child":
        i, k = t[1], t[2]
        if k == NIL:
            return i
        if leaf_last(k):
            out = i
            for _ in range(2 ** m):
                out = ("child", out, k[1])
            return out
        return ("child", i, E2(m, k))
    if t[0] == "unit":
        i, l = t[1], t[2]
        if l == NIL:
            return t
        if leaf_last(l):
            out = i
            for _ in range(2 ** m):
                out = ("unit", out, l[1])
            return out
        return ("unit", i, E2(m, l))
    i, p, q = t[1], t[2], t[3]
    if q == NIL:
        return t
    if leaf_last(q):
        out = i
        for _ in range(2 ** m):
            out = ("gen", out, p, q[1])
        return out
    return ("gen", i, p, E2(m, q))


# ---- the comparison ------------------------------------------------------------------------------
def compare(s, mmax=2) -> str:
    t = term_of(s)
    if pattern_of(t) != s:
        return "round trip"
    p = gr.to_blp(s)
    c = B.case(p)
    n = steps2(t)
    if c == "successor":
        ok = n == 0 and t[2] == NIL and pattern_of(t[1]) == s[:-1]
        return "ok" if ok else "successor"
    if c == "M":
        if n == 0:
            return "transient: type"
        return "ok" if pattern_of(M2(t)) == gr.from_blp(B.M(p)) else "transient: result"
    if c == "limit":
        if n != 0 or t[2] == NIL:
            return "limit: type"
        for m in range(mmax + 1):
            if pattern_of(E2(m, t)) != gr.from_blp(B.E(p, m)):
                return "limit: term %d" % m
        return "ok"
    return "other: " + c


def facts(max_rows=9):
    res = collections.Counter()
    bad = {}
    for s in L2.patterns(max_rows, need_gen=False):
        tag = compare(s)
        res[tag] += 1
        if tag != "ok":
            bad.setdefault(tag, s)
    return {"placed patterns (<= %d rows)" % max_rows: sum(res.values()),
            "of these with a generator row": sum(1 for s in L2.patterns(max_rows)),
            "rule on the term = operation on the pattern": res["ok"],
            "failures": {k: n for k, n in res.items() if k != "ok"}}, bad


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    out, _ = facts(n)
    json.dump({"what": "the rules of RankTwo.lean against Qi's operations", "check": out},
              sys.stdout, indent=1)
    print()
