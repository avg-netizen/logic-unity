"""A-R22.  The rules of RankOp.lean are Qi's operations on patterns with transfer rows.

lean/LogicUnity/TrackA/RankOp.lean defines steps3, M3, E3 on the terms U3 (unit forests
with transfer markers) and proves that Qi's rank recursion over them gives the operator
valuation (theorem_J3).  This module mirrors the three definitions, translates patterns
(rows N, C and own-triple transfer rows T in limit forests) to terms and back, and compares
with the general implementation blp.py on every such pattern up to a size bound.

Terms: ("nil",) | ("child", init, kids) | ("unit", init, lam) | ("tr", init).
Runs in a few seconds.
"""
from __future__ import annotations

import collections
import json
import sys

import base_rows as br
import blp as B
import level3 as L3

NIL = ("nil",)


def items_term(items):
    t = NIL
    for it in items:
        t = ("child", t, items_term(it[1])) if it[0] == "child" else ("unit", t, forest_term(it[1]))
    return t


def forest_term(roots):
    t = NIL
    for r in roots:
        t = ("tr", t) if r == ("tr",) else ("child", t, items_term(r))
    return t


def term_of(seq):
    roots = L3.parse(seq)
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

    def top(t):
        if t == NIL:
            return
        top(t[1])
        rows.append(("N", 0))
        items(t[2], len(rows) + 2, 0)
    top(term)
    return tuple(rows)


# ---- the rules, as in RankOp.lean ---------------------------------------------------------
def steps3(t):
    if t == NIL or t[0] == "tr":
        return 0
    if t[0] == "child":
        return steps3(t[2])
    i, l = t[1], t[2]
    if l == NIL or l[0] == "tr":
        return steps3(i) + 1
    return steps3(l)


def M3(t):
    if t == NIL or t[0] == "tr":
        return t
    if t[0] == "child":
        return ("child", t[1], M3(t[2]))
    i, l = t[1], t[2]
    if l == NIL:
        return ("child", i, i)
    if l[0] == "tr":
        return ("unit", i, ("child", l[1], i))
    return ("unit", i, M3(l))


def leaf_last(k):
    return k[0] == "child" and k[2] == NIL


def E3(m, t):
    if t == NIL or t[0] == "tr":
        return t
    if t[0] == "child":
        i, k = t[1], t[2]
        if k == NIL:
            return i
        if leaf_last(k):
            out = i
            for _ in range(2 ** m):
                out = ("child", out, k[1])
            return out
        return ("child", i, E3(m, k))
    i, l = t[1], t[2]
    if l == NIL or l[0] == "tr":
        return t
    if leaf_last(l):
        out = i
        for _ in range(2 ** m):
            out = ("unit", out, l[1])
        return out
    return ("unit", i, E3(m, l))


def compare(s, mmax=2) -> str:
    t = term_of(s)
    if pattern_of(t) != s:
        return "round trip"
    p = br.to_blp(s)
    c = B.case(p)
    n = steps3(t)
    if c == "successor":
        return "ok" if n == 0 and t[2] == NIL and pattern_of(t[1]) == s[:-1] else "successor"
    if c == "M":
        if n == 0:
            return "transient: type"
        return "ok" if pattern_of(M3(t)) == br.from_blp(B.M(p)) else "transient: result"
    if c == "limit":
        if n != 0 or t[2] == NIL:
            return "limit: type"
        for m in range(mmax + 1):
            if pattern_of(E3(m, t)) != br.from_blp(B.E(p, m)):
                return "limit: term %d" % m
        return "ok"
    return "other: " + c


def facts(max_rows=9):
    res = collections.Counter()
    bad = {}
    for s in L3.patterns(max_rows):
        tag = compare(s)
        res[tag] += 1
        if tag != "ok":
            bad.setdefault(tag, s)
    return {"patterns with a transfer row (<= %d rows)" % max_rows: sum(res.values()),
            "rule on the term = operation on the pattern": res["ok"],
            "failures": {k: n for k, n in res.items() if k != "ok"}}, bad


# ---- the named terms of TransferValues.lean ----------------------------------------------
def trs(k):
    t = NIL
    for _ in range(k):
        t = ("tr", t)
    return t


def unitK(k):
    return ("unit", NIL, ("child", trs(k), NIL))


def theta_term(k):
    """Lean: theta k -- p_ep with k transfer rows before its limit row."""
    return ("child", NIL, ("child", NIL, unitK(k)))


def sigma_end_term(k):
    """Lean: sigmaEnd k -- k+1 leaf roots, then a root whose child carries the unit."""
    roots = NIL
    for _ in range(k + 1):
        roots = ("child", roots, NIL)
    return ("child", roots, ("child", NIL, unitK(k)))


def named_terms_check(kmax=5):
    """The Lean terms are the terms of the patterns Theta_(k+1) and of the end pattern of
    Sigma_(k+2) (reached from Sigma_(k+2) by Qi's transient steps)."""
    out = []
    for k in range(kmax + 1):
        end, steps = br.chain_end(br.sigma(k + 2))
        out.append({"k": k,
                    "theta k is the term of Theta_(k+1)": term_of(L3.theta(k + 1)) == theta_term(k),
                    "sigmaEnd k is the term of the end pattern of Sigma_(k+2)":
                        term_of(br.from_blp(end)) == sigma_end_term(k),
                    "transient steps from Sigma_(k+2)": steps})
    return out


# ---- placement (TransferRange.lean: Ok, OkF, Mid, Top) -------------------------------------
import functools
import itertools


@functools.lru_cache(maxsize=None)
def terms(kind, n):
    """All terms with n rows of the given kind: 'ok' (items of a node of depth >= 2), 'okf'
    (limit forest), 'mid' (items of a root), 'top' (whole pattern)."""
    if n == 0:
        return (NIL,)
    out = []
    for a in range(n):
        b = n - 1 - a
        if kind == "ok":
            out += [("child", i, k) for i in terms("ok", a) for k in terms("ok", b)]
            out += [("unit", i, l) for i in terms("ok", a) for l in terms("okf", b)]
        elif kind == "okf":
            out += [("child", l, k) for l in terms("okf", a) for k in terms("ok", b)]
        elif kind == "mid":
            out += [("child", i, k) for i in terms("mid", a) for k in terms("ok", b)]
        else:
            out += [("child", i, k) for i in terms("top", a) for k in terms("mid", b)]
    if kind == "okf":
        out += [("tr", l) for l in terms("okf", n - 1)]
    return tuple(out)


def all_sequences(n):
    """All sequences of exactly n rows N, C, T that parse."""
    level = [()]
    for _ in range(n):
        level = [s + (r,) for s in level for r in L3.options(len(s) + 3)
                 if L3.parse(s + (r,)) is not None]
    return level


def placement_facts(max_rows=7):
    """Top terms with n rows <-> sequences of n rows that parse, one to one."""
    out = []
    for n in range(max_rows + 1):
        tops = terms("top", n)
        seqs = all_sequences(n)
        back = sum(1 for t in tops
                   if L3.parse(pattern_of(t)) is not None and term_of(pattern_of(t)) == t)
        fwd = set(term_of(q) for q in seqs)
        out.append({"rows": n, "Top terms": len(tops), "sequences that parse": len(seqs),
                    "Top terms whose pattern parses back to them": back,
                    "terms of sequences": len(fwd),
                    "every term of a sequence is Top": fwd <= set(tops)})
    return out


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    out, _ = facts(n)
    json.dump({"what": "the rules of RankOp.lean against Qi's operations", "check": out,
               "named terms": named_terms_check(), "placement": placement_facts()},
              sys.stdout, indent=1)
    print()
