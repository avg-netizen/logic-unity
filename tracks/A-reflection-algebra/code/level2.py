"""A-R17.  Does the level-two valuation give Qi's rank?  A check on all small patterns.

Patterns: sequences of rows N, C, G (gen_rows.py) that parse as *placed* terms -- unit
forests in which a limit row over a continuation row may carry one generator row, followed
only by rows below it (lean/LogicUnity/TrackA/LevelTwo.lean: U2, Placed).  The valuation
V2 is the Lean valuation t2, computed in the notation system of veb.py.

For every such pattern up to a size bound, Qi's operation at the last row is applied by the
general implementation (blp.py), and the conditions that "rank = V2" requires are tested:

    successor (last row a root):   V2(p) = V2(p without the row) + 1
    transient (M):                 M p is again a placed pattern and V2(M p) = V2(p)
    limit:                         E(m) p are placed patterns, V2(E(0)) < V2(E(1)) < V2(E(2)) < V2(p)
    not copyable:                  V2(p) = V2(p without the row)

These are the same conditions that were checked for unit forests before Theorem J was
proved (units.py).  They do not prove the limit case (that the supremum of the terms is the
value); the suprema in the simplest cases are kernel-checked in PairLimit.lean.

Runs in a few seconds.
"""
from __future__ import annotations

import collections
import itertools
import json
import sys

import blp as B
import gen_rows as gr
import veb as v


# ---- terms ------------------------------------------------------------------------------
# node = list of items; item = ("child", node) | ("unit", [limit roots]) | ("gen",)
def parse(seq):
    """Roots of the placed term described by seq, or None."""
    roots = []
    stack = []                 # (row index, items or limit-root list, parent row, is_C)
    gen_seen = set()           # rows that already carry a generator row
    for i, row in enumerate(seq, 3):
        if row[0] == "N":
            a = row[1]
            items = []
            if a == 0:
                roots.append(items)
                stack = [(i, items, 0, False)]
                continue
            while stack and stack[-1][0] != a:
                stack.pop()
            if not stack:
                return None
            if stack[-1][3]:
                stack[-1][1].append(items)                 # a limit root over a C row
            else:
                stack[-1][1].append(("child", items))
            stack.append((i, items, a, False))
        elif row[0] == "C":
            _, x, y = row
            while stack and stack[-1][0] != y:
                stack.pop()
            if not stack or stack[-1][3] or stack[-1][2] != x or x == 0 or y in gen_seen:
                return None
            limit_roots = []
            stack[-1][1].append(("unit", limit_roots))
            stack.append((i, limit_roots, y, True))
        else:
            _, x, y, c, d = row
            while stack and stack[-1][0] != d:
                stack.pop()
            if (not stack or stack[-1][3] or stack[-1][2] != c or seq[c - 3] != ("C", x, y)
                    or d in gen_seen):
                return None
            gen_seen.add(d)
            stack[-1][1].append(("gen",))
    return roots


def t_items(items):
    t = v.ZERO
    for item in items:
        if item[0] == "child":
            t = v.add(t, v.omega_pow(t_items(item[1])))
        elif item[0] == "unit":
            t = v.J(lam(item[1]), t)
        else:
            raise ValueError("a generator row outside a limit forest")
    return t


def lam(limit_roots):
    l = v.ZERO
    for items in limit_roots:
        k = next((j for j, it in enumerate(items) if it[0] == "gen"), None)
        if k is None:
            l = v.add(l, v.omega_pow(t_items(items)))
        else:
            l = v.H(l, t_items(items[:k]), t_items(items[k + 1:]))
    return l


def V2(seq):
    roots = parse(seq)
    if roots is None:
        return None
    out = v.ZERO
    for items in roots:
        out = v.add(out, v.omega_pow(t_items(items)))
    return out


# ---- the check ----------------------------------------------------------------------------
def check(s, mmax=2) -> str:
    p, val, last = gr.to_blp(s), V2(s), s[-1]
    c = B.case(p)
    if c == "successor":
        return "ok" if v.cmp(v.add(V2(s[:-1]), v.ONE), val) == 0 else "successor: value"
    if c == "limit":
        prev = None
        for m in range(mmax + 1):
            e = gr.from_blp(B.E(p, m))
            ve = V2(e) if e is not None else None
            if ve is None:
                return "limit: term leaves the class"
            if (prev is not None and not v.lt(prev, ve)) or not v.lt(ve, val):
                return "limit: values"
            prev = ve
        return "ok"
    if c == "M":
        e = gr.from_blp(B.M(p))
        ve = V2(e) if e is not None else None
        if ve is None:
            return "transient: result leaves the class"
        return "ok" if v.cmp(ve, val) == 0 else "transient: value"
    if c == "del":
        return "ok" if v.cmp(V2(s[:-1]), val) == 0 else "not copyable: value"
    return "other"


def patterns(max_rows, need_gen=True):
    """Placed patterns (prefix-closed enumeration)."""
    stack = [()]
    while stack:
        s = stack.pop()
        if s and (not need_gen or any(r[0] == "G" for r in s)):
            yield s
        if len(s) < max_rows:
            for r in gr.options(len(s) + 3):
                t = s + (r,)
                if parse(t) is not None:
                    stack.append(t)


def facts(max_rows=9):
    res = collections.Counter()
    kinds = collections.Counter()
    bad = {}
    for s in patterns(max_rows):
        tag = check(s)
        res[tag] += 1
        kinds[B.case(gr.to_blp(s))] += 1
        if tag != "ok":
            bad.setdefault(tag, s)
    return {"placed patterns with a generator row (<= %d rows)" % max_rows: sum(res.values()),
            "by last-row rule": dict(kinds), "consistent": res["ok"],
            "failures": {k: n for k, n in res.items() if k != "ok"},
            "first failing pattern per kind": {k: gr.B.show(gr.to_blp(s)) for k, s in bad.items()}}, bad


def from_eps_ord(a):
    """Convert a value of eps_ord.py (Theorem J's notation) to veb.py notation."""
    out = v.ZERO
    for (kind, arg), coeff in a:
        term = v.omega_pow(from_eps_ord(arg)) if kind == "w" else v.eps(from_eps_ord(arg))
        for _ in range(coeff):
            out = v.add(out, term)
    return out


def agreement_with_theorem_R_prime(max_rows=9):
    """On the G-sequences of gen_rows.py the rank is known (Theorem R' and Theorem J):
    V(X(s)).  V2 must give the same ordinal; outside that class V2 must be >= phi(2,0)."""
    import units as un
    p20 = v.phi(2, v.ZERO)
    inside = same = outside = big = 0
    for s in patterns(max_rows):
        val = V2(s)
        if gr.in_class(s):
            inside += 1
            same += v.cmp(from_eps_ord(un.V(un.parse(gr.X(s)))), val) == 0
        else:
            outside += 1
            big += v.le(p20, val)
    return {"patterns that are G-sequences": inside, "V2 equals the proved rank": same,
            "other patterns": outside, "of these with V2 >= phi(2,0)": big}


NAMED = {
    "PHI2": gr.PHI2,
    "PSI2 (second pair limit)": gr.PSI2,
    "PSI_W (two rows below, after the generator row)": gr.PSI_W,
    "PHI2, then a row below the pair-limit row": gr.PHI2 + (("N", 8),),
    "PHI2 + root": gr.PHI2 + (("N", 0),),
}


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    out, _ = facts(n)
    json.dump({"what": "level-two valuation against Qi's operations",
               "check": out,
               "agreement with the proved ranks": agreement_with_theorem_R_prime(min(n, 9)),
               "named values": {k: v.show(V2(s)) for k, s in NAMED.items()}}, sys.stdout, indent=1)
    print()
