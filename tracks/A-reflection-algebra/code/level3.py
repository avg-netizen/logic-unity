"""A-R21.  Transfer rows in limit forests: an operator valuation, checked against Qi's rules.

Patterns: rows N, C and transfer rows T(x, y, c) with the unit's own triple (row c is
C(x, y)), placed at the top level of the limit forest of that unit.  As a last row such a
row is replaced by a limit row over c that carries a copy of everything the node y has
before the unit (Lemma M', A-R13).  In the middle it is a marker "tr": when the unit is
repeated, each copy reads the items of the node to ITS left.

Valuation (notes A-R21).  A unit on a node whose earlier items have value t is evaluated by
an OPERATOR built from its limit forest, read left to right, and applied to t:
    start              Op = (t -> t + w^t)
    ordinary limit row with items of value r      Op := Hier Op (w^r)    (Op iterated w^(w^r) times)
    transfer row                                   Op := (t -> Hier Op (w^t) (t))
For a limit forest without transfer rows this is J_l(t), the valuation of Theorem J.  With
transfer rows the operators leave the epsilon level:
    Sigma_3's end pattern   [tr, leaf]       ->  the next fixed point of e_.       phi(2, .)
    Sigma_4's end pattern   [tr, tr, leaf]   ->  the next fixed point of phi(2, .)  phi(3, .)
Operators are kept in closed form:
    ("J", l, mode)        t -> J_(l + m(t))(t)
    ("L", k, c, mode, f)  t -> phi(k, index_k(max(t, f)) + (-1 + w^(c + m(t))))    (k >= 2)
with m(t) = 0, w^t or -1 + w^t according to mode; "L", k, c is the hierarchy at index c over
"next value of phi(k, .)".

The check is the one of level2.py: on every such pattern up to a size bound, Qi's operation
at the last row (blp.py) stays in the class, a successor step adds 1, a transient step
preserves the value, and the terms E(0), E(1), E(2) of a limit increase and stay below.

Runs in a few seconds.
"""
from __future__ import annotations

import collections
import itertools
import json
import sys

import base_rows as br
import blp as B
import veb as v


# ---- operators ----------------------------------------------------------------------------
def m_of(mode, t):
    if mode == 0:
        return v.ZERO
    w = v.omega_pow(t)
    return w if mode == 1 else v.sub1(w)


def apply_op(op, t):
    if op[0] == "J":
        _, l, mode = op
        return v.J(v.add(l, m_of(mode, t)), t)
    _, k, c, mode, f = op
    ceff = v.add(c, m_of(mode, t))
    return v.phi(k, v.add(v.index(k, v.vmax(t, f)), v.sub1(v.omega_pow(ceff))))


def hier(op, c):
    """Hier op c: op iterated w^c times (c = 0: op itself)."""
    if not c:
        return op
    if op[0] == "J":
        _, l, mode = op
        if mode == 0:
            return ("J", v.add(l, c), 0)
        return ("L", 2, v.sub1(c), 0, l)
    _, k, c0, mode, f = op
    if mode == 0:
        return ("L", k, v.add(c0, c), 0, f)
    return ("L", k + 1, v.sub1(c), 0, v.vmax(f, c0))


def diag(op):
    """t -> Hier op (w^t) (t)."""
    if op[0] == "J":
        _, l, mode = op
        if mode == 0:
            return ("J", l, 1)
        return ("L", 2, v.ZERO, 2, l)
    _, k, c0, mode, f = op
    if mode == 0:
        return ("L", k, c0, 1, f)
    return ("L", k + 1, v.ZERO, 2, v.vmax(f, c0))


START = ("J", v.ZERO, 0)


# ---- terms ----------------------------------------------------------------------------------
# node = list of items; item = ("child", node) | ("unit", [limit roots]); a limit root is a
# node (list) or the marker ("tr",)
def parse(seq):
    roots = []
    stack = []                 # (row index, items or limit-root list, parent row, is_C)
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
                stack[-1][1].append(items)
            else:
                stack[-1][1].append(("child", items))
            stack.append((i, items, a, False))
        elif row[0] == "C":
            _, x, y = row
            while stack and stack[-1][0] != y:
                stack.pop()
            if not stack or stack[-1][3] or stack[-1][2] != x or x == 0:
                return None
            limit_roots = []
            stack[-1][1].append(("unit", limit_roots))
            stack.append((i, limit_roots, y, True))
        elif row[0] == "T":
            _, x, y, c = row
            while stack and stack[-1][0] != c:
                stack.pop()
            if not stack or not stack[-1][3] or seq[c - 3] != ("C", x, y):
                return None
            stack[-1][1].append(("tr",))
        else:
            return None
    return roots


def t_items(items):
    t = v.ZERO
    for item in items:
        if item[0] == "child":
            t = v.add(t, v.omega_pow(t_items(item[1])))
        else:
            op = START
            for root in item[1]:
                op = diag(op) if root == ("tr",) else hier(op, v.omega_pow(t_items(root)))
            t = apply_op(op, t)
    return t


def V3(seq):
    roots = parse(seq)
    if roots is None:
        return None
    out = v.ZERO
    for items in roots:
        out = v.add(out, v.omega_pow(t_items(items)))
    return out


# ---- the check --------------------------------------------------------------------------------
def check(s, mmax=2) -> str:
    p, val = br.to_blp(s), V3(s)
    c = B.case(p)
    if c == "successor":
        return "ok" if v.cmp(v.add(V3(s[:-1]), v.ONE), val) == 0 else "successor: value"
    if c == "limit":
        prev = None
        for m in range(mmax + 1):
            e = br.from_blp(B.E(p, m))
            ve = V3(e) if e is not None else None
            if ve is None:
                return "limit: term leaves the class"
            if (prev is not None and not v.lt(prev, ve)) or not v.lt(ve, val):
                return "limit: values"
            prev = ve
        return "ok"
    if c == "M":
        e = br.from_blp(B.M(p))
        ve = V3(e) if e is not None else None
        if ve is None:
            return "transient: result leaves the class"
        return "ok" if v.cmp(ve, val) == 0 else "transient: value"
    if c == "del":
        return "ok" if v.cmp(V3(s[:-1]), val) == 0 else "not copyable: value"
    return "other"


def options(i):
    yield ("N", 0)
    for a in range(3, i):
        yield ("N", a)
    for x, y in itertools.combinations(range(3, i), 2):
        yield ("C", x, y)
    for q in itertools.combinations(range(3, i), 3):
        yield ("T",) + q


def patterns(max_rows):
    stack = [()]
    while stack:
        s = stack.pop()
        if any(r[0] == "T" for r in s):
            yield s
        if len(s) < max_rows:
            for r in options(len(s) + 3):
                t = s + (r,)
                if parse(t) is not None:
                    stack.append(t)


def facts(max_rows=9):
    res = collections.Counter()
    kinds = collections.Counter()
    bad = {}
    top = None
    for s in patterns(max_rows):
        tag = check(s)
        res[tag] += 1
        kinds[B.case(br.to_blp(s))] += 1
        if tag != "ok":
            bad.setdefault(tag, s)
        val = V3(s)
        if top is None or v.lt(top, val):
            top = val
    return {"patterns with a transfer row (<= %d rows)" % max_rows: sum(res.values()),
            "by last-row rule": dict(kinds), "consistent": res["ok"],
            "failures": {k: n for k, n in res.items() if k != "ok"},
            "largest value": v.show(top) if top is not None else None}, bad


def sigma_values(kmax=7):
    """V3 of the end pattern of Sigma_k (k roots, then (2, y, y+1, y+2)/1)."""
    out = {}
    for k in range(3, kmax + 1):
        end, _ = br.chain_end(br.sigma(k))
        out["Sigma_%d" % k] = v.show(V3(br.from_blp(end)))
    return out


def theta(n):
    """p_ep with n - 1 transfer rows inserted before its limit row."""
    return (("N", 0), ("N", 3), ("C", 3, 4)) + (("T", 3, 4, 5),) * (n - 1) + (("N", 5),)


def theta_values(nmax=6):
    return {"Theta_%d (%d rows)" % (n, n + 5): v.show(V3(theta(n))) for n in range(1, nmax + 1)}


def agreement_with_theorem_R2(max_rows=9):
    """Where the rank is known by Theorem R'' (TG-sequences), V3 must equal it."""
    import level2 as L2
    import units as un
    inside = same = outside = big = 0
    p20 = v.phi(2, v.ZERO)
    for s in patterns(max_rows):
        val = V3(s)
        if br.in_class(s):
            inside += 1
            same += v.cmp(L2.from_eps_ord(un.V(un.parse(br.X(s)))), val) == 0
        else:
            outside += 1
            big += v.le(p20, val)
    return {"patterns that are TG-sequences": inside, "V3 equals the proved rank": same,
            "other patterns": outside, "of these with V3 >= phi(2,0)": big}


def descendants(kmax=6, limit=400):
    """Follow Qi's operations from the end patterns of Sigma_4, ..., checking each pattern."""
    out = {}
    for k in range(4, kmax + 1):
        end, _ = br.chain_end(br.sigma(k))
        seen, todo, res = set(), [br.from_blp(end)], collections.Counter()
        while todo and len(seen) < limit:
            s = todo.pop()
            if not s or s in seen:
                continue
            seen.add(s)
            res[check(s)] += 1
            p = br.to_blp(s)
            c = B.case(p)
            if c == "successor":
                todo.append(s[:-1])
            elif c == "M":
                todo.append(br.from_blp(B.M(p)))
            elif c == "limit":
                for m in (0, 1):
                    e = br.from_blp(B.E(p, m))
                    if e is not None and len(e) <= 40:
                        todo.append(e)
        out["Sigma_%d" % k] = {"patterns visited": len(seen), "consistent": res["ok"]}
    return out


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    out, _ = facts(n)
    json.dump({"what": "operator valuation for transfer rows, against Qi's operations",
               "check": out,
               "agreement with the proved ranks": agreement_with_theorem_R2(n),
               "descendants of the end patterns": descendants(),
               "Sigma_k": sigma_values(), "Theta_n": theta_values()}, sys.stdout, indent=1)
    print()
