"""A-R18.  A continuation row with critical point at the base, and transfer rows in the middle.

Part 1 (replacement for transfer rows).  Sequences of rows N, C, G, T where
T(x, y, c) = (x, y, c, i, i+1)/2 is a transfer row with the unit's own triple: row c is
C(x, y).  As last row it is replaced by a copy of rows y..c-1 with x -> c (Lemma M',
A-R13): a new limit row over c carrying a copy of everything the node y had before c.
Class TG: WF (row c is C(x, y), for T and for G rows), NEST (every block a row refers to
-- including the block of the row a T or G row creates -- contains only T and G rows whose
own copied region starts at or after the block start), and X(s), the in-place expansion of
all T and G rows, is defined and a unit forest.  Checked: closure under Qi's operations and
commutation with X, on every sequence up to a size bound (Theorem R'', notes A-R18).

Part 2 (the base-critical row).  Sigma_k = k roots followed by C(2, y), y the last root:
(2, y, y+1, y+2)/1 -- the kind of row that distinguishes Qi's p_BO.  Its transient chain
ends in
    k roots,  N(y),  C(y, y+1),  T(y, y+1, y+2) repeated k-2 times,  N(y+2)
for k >= 3 (a unit on a new child of the last root; the earlier roots have become transfer
rows of that unit; a limit row over the continuation row), in the canonical pattern of w^w
for k = 1 and in a unit forest of rank e_0 for k = 2.  For k >= 3 the fundamental sequence
of the end pattern consists of TG-sequences whose ranks are towers of epsilon numbers.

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
        elif r[0] == "T":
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
        elif len(r) == 5 and l == 2 and r[0] >= 3:
            out.append(("T",) + r[:3])
        else:
            return None
    return tuple(out)


def remap(row, f):
    return (row[0],) + tuple(f(e) for e in row[1:]) if row[0] in "GT" else mx.remap(row, f)


def refs(row):
    return row[1:] if row[0] != "N" else ((row[1],) if row[1] else ())


def region(row):
    """(first row copied, row after the last one copied, map of the references below)."""
    if row[0] == "G":
        _, x, y, c, d = row
        return c, d, {x: c, y: d}
    _, x, y, c = row
    return y, c, {x: c}


def expand_last(prefix, row):
    """Rows that replace a T or G row placed after prefix; None if not copyable."""
    lo, hi, sub = region(row)
    i = len(prefix) + 3
    block = prefix[lo - 3:hi - 3]
    x = min(sub)
    if any(x < e < lo and e not in sub for r in block for e in refs(r)):
        return None
    f = lambda e: sub[e] if e in sub else (e + i - lo if e >= lo else e)
    return tuple(remap(r, f) for r in block)


def X(s):
    """Expand every T and G row in place, left to right."""
    out, shift = [], []
    fmap = lambda e: e + sum(dl for (k, dl) in shift if e > k)
    for i, r in enumerate(s, 3):
        r2 = remap(r, fmap)
        if r2[0] in "GT":
            ex = expand_last(tuple(out), r2)
            if ex is None:
                return None
            out.extend(ex); shift.append((i, len(ex) - 1))
        else:
            out.append(r2)
    return tuple(out)


def wf(s) -> bool:
    return all(s[r[3] - 3] == ("C", r[1], r[2]) for r in s if r[0] in "GT")


def blocks(row, i):
    if row[0] == "N":
        return [(row[1], i - 1)] if row[1] else []
    if row[0] == "C":
        return [(row[2], i - 1)]
    if row[0] == "G":
        return [(row[3], row[4] - 1), (row[4], i - 1)]   # copied rows; block of the new C(c, d)
    return [(row[2], row[3] - 1), (row[3], i - 1)]       # copied rows; block of the new N(c)


def nest(s) -> bool:
    for i, r in enumerate(s, 3):
        for b, e in blocks(r, i):
            for k in range(b, e + 1):
                rk = s[k - 3]
                if rk[0] in "GT" and region(rk)[0] < b:
                    return False
    return True


def in_class(s) -> bool:
    if s is None or not wf(s) or not nest(s):
        return False
    x = X(s)
    return x is not None and un.parse(x) is not None


def value(s):
    """Rank of a TG-sequence by Theorem R'': the value of the unit forest X(s)."""
    return un.V(un.parse(X(s)))


# ---- Theorem R'': closure and commutation -------------------------------------------------
def commutes(s) -> str:
    p, xs = to_blp(s), X(s)
    st, c, last = mx.step(xs), B.case(p), s[-1]
    if last == ("N", 0):
        return "ok" if c == "successor" and in_class(s[:-1]) else "successor"
    if last[0] == "N":
        if c != "limit":
            return "limit type"
        for m in range(3):
            e = from_blp(B.E(p, m))
            if not in_class(e) or X(e) != st[1](m):
                return "limit"
        return "ok"
    if last[0] == "C":
        if st[0] == "del":
            return "ok" if c == "del" and in_class(s[:-1]) else "inert"
        e = from_blp(B.M(p)) if c == "M" else None
        return "ok" if in_class(e) and X(e) == st[1] else "continuation"
    e = from_blp(B.M(p)) if c == "M" else None
    return "ok" if in_class(e) and X(e) == xs else "transfer or generator"


def options(i):
    yield ("N", 0)
    for a in range(3, i):
        yield ("N", a)
    for x, y in itertools.combinations(range(3, i), 2):
        yield ("C", x, y)
    for q in itertools.combinations(range(3, i), 3):
        yield ("T",) + q
    for q in itertools.combinations(range(3, i), 4):
        yield ("G",) + q


def sequences(max_rows):
    """TG-sequences with at least one T row (prefix-closed enumeration)."""
    stack = [()]
    while stack:
        s = stack.pop()
        if any(r[0] == "T" for r in s):
            yield s
        if len(s) < max_rows:
            for r in options(len(s) + 3):
                t = s + (r,)
                if wf(t) and nest(t):
                    x = X(t)
                    if x is not None and un.parse(x) is not None:
                        stack.append(t)


def theorem_R2_facts(max_rows=9):
    res = collections.Counter(commutes(s) for s in sequences(max_rows))
    return {"TG-sequences with a transfer row (<= %d rows)" % max_rows: sum(res.values()),
            "closed and commuting": res["ok"],
            "failures": {k: n for k, n in res.items() if k != "ok"}}


# ---- the base-critical continuation row ---------------------------------------------------
def sigma(k):
    """k roots, then (2, y, y+1, y+2)/1 with y the last root (index k + 2)."""
    p = to_blp((("N", 0),) * k)
    y = k + 2
    return p[0] + ((2, y, y + 1, y + 2),), p[1] + (1,)


def chain_end(p, max_steps=200):
    """Follow transient steps (and deletions) until a row of successor or limit type is last."""
    n = 0
    while B.case(p) in ("M", "del") and n < max_steps:
        p = B.M(p) if B.case(p) == "M" else B.delete(p)
        n += 1
    return p, n


def predicted_end(k):
    y = k + 2
    return (("N", 0),) * k + (("N", y), ("C", y, y + 1)) + (("T", y, y + 1, y + 2),) * (k - 2) + (("N", y + 2),)


def items(j):
    """Lean: Items j -- j units, the limit forest of each one limit row carrying a copy."""
    it = ()
    for _ in range(j):
        it = it + (("unit", (it,)),)
    return it


def Q(j):
    """Lean: Q j -- two roots, and a third root with one child carrying items(j)."""
    return ((), (), (("child", items(j)),))


def step_growth():
    """Largest step of a row at the end of the transient chain, for a few small patterns
    followed by one base-critical row (observation only)."""
    bases = {"2 roots": (("N", 0),) * 2, "3 roots": (("N", 0),) * 3,
             "w+1": (("N", 0), ("N", 3), ("N", 0))}
    out = {}
    for name, s in bases.items():
        p = to_blp(s)
        i = B.length(p) + 1
        for d in [k for k, r in enumerate(s, 3) if r == ("N", 0)]:
            for label, row, l in (("C(2,%d)" % d, (2, d, i, i + 1), 1),
                                  ("G(0,1,2,%d)" % d, (0, 1, 2, d, i, i + 1), 2)):
                end, n = chain_end((p[0] + (row,), p[1] + (l,)))
                out["%s + %s" % (name, label)] = {"rows at the end": B.length(end),
                                                  "largest step": max(end[1])}
    return out


def sigma_facts(kmax=7, mmax=2):
    out = []
    for k in range(1, kmax + 1):
        p = sigma(k)
        end, n = chain_end(p)
        s = from_blp(end)
        row = {"k": k, "rows": B.length(p), "is a blp": B.is_blp(p), "transient steps": n,
               "type of the end pattern": B.case(end)}
        if k <= 2:
            row["end pattern is a unit forest of rank"] = eo.show(un.V(un.parse(s)))
        else:
            row["end pattern as predicted"] = s == predicted_end(k)
            terms = []
            for m in range(mmax + 1):
                e = from_blp(B.E(end, m))
                terms.append({"m": m, "TG-sequence": in_class(e), "rank": eo.show(value(e)),
                              "expansion is the unit forest Q(2^m)": k == 3 and un.parse(X(e)) == Q(2 ** m)})
            row["fundamental sequence"] = terms
        out.append(row)
    return out


def next_term_facts(kmax=6, mmax=2):
    """The first term of the fundamental sequence of the end pattern of Sigma_(k+1) reduces,
    by transient steps, to the end pattern of Sigma_k with one more root in front.  For
    k = 3 that pattern has rank phi(2,0) (as Sigma_3), so r(Sigma_4) > phi(2,0)."""
    out = []
    for k in range(3, kmax + 1):
        end, _ = chain_end(sigma(k + 1))
        first, n = chain_end(B.E(end, 0))
        s = from_blp(first)
        y = k + 3
        want = (("N", 0),) * (k + 1) + (("N", y), ("C", y, y + 1)) + (("T", y, y + 1, y + 2),) * (k - 2) + (("N", y + 2),)
        row = {"k": k, "transient steps": n, "E(0) of the end of Sigma_(k+1) reduces to the end of Sigma_k plus a root": s == want}
        if k == 3:
            terms = []
            for m in range(mmax + 1):
                e = from_blp(B.E(first, m))
                terms.append({"m": m, "TG-sequence": in_class(e), "rank": eo.show(value(e))})
            row["its fundamental sequence"] = terms
        out.append(row)
    return out


if __name__ == "__main__":
    json.dump({"what": "transfer rows in the middle; a continuation row with critical point at the base",
               "Theorem R''": theorem_R2_facts(9),
               "Sigma_k": sigma_facts(),
               "steps of rows produced by base-critical rows": step_growth(),
               "first terms of Sigma_(k+1)": next_term_facts()}, sys.stdout, indent=1)
    print()
