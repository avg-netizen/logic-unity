"""A-R28.  Marker forests: transfer rows that carry children.  A valuation, checked against
Qi's rules; the relocated base revisited; LU-A-C9 decided at the executed level.

Patterns: rows N, C, T as in level3.py, and in addition
  * N(a) with a the index of a transfer row: a limit row whose parent is the transfer row,
    "a child of the marker"; below it anything a node can carry (children, units, their
    limit forests, markers with children again);
  * K(x, y, c, a) = (x, y, c, a, i, i+1)/3 on the triple of a unit whose marker lies above
    row a (the rows produced by the relocated base, A-R25).  As a last row Qi's M replaces
    it by N(a) carrying a copy of the items that the node y has before the unit -- a
    transfer into the marker.  In the middle it is a child of a that begins with a PENDING
    copy of those items.

Valuation (LU-A-D13, corrected for K rows in LU-A-D16).  A marker with children of value
kappa is the marker repeated w^kappa times:
    Op := Delta^(w^kappa) Op,   Delta(g)(t) = Hier g (w^t)(t),   suprema at limits;
a pending copy counts as the value t of the earlier items of the node of its unit.
In closed form (operators of level3.py, levels now ordinals; lev(Op) = 1 for "J"):
    kappa = 0:   diag(Op)
    kappa >= 1:  ("L", lev(Op) + w^kappa, 0, 0, f')     t -> the next value of
                                                       phi(lev(Op) + w^kappa, .) above max(t, f').
With a pending copy kappa depends on t, so the level of the operator depends on its
argument; such an operator is only evaluated at its node, and only if nothing follows it
in the limit forest (otherwise the pattern is reported as "not evaluated").

The check is that of level3.py: on every pattern of the class up to a size bound, Qi's
operation at the last row (blp.py) stays in the class, a successor step adds 1, a transient
step preserves the value, and the terms E(0), E(1), E(2) of a limit increase and stay below.

Runs in about twenty seconds for nine rows.
"""
from __future__ import annotations

import collections
import itertools
import json
import sys

import blp as B
import level3 as L3
import veb2 as v


# ---- operators (level3.py with ordinal levels) ---------------------------------------------
def m_of(mode, t):
    if mode == 0:
        return v.ZERO
    w = v.omega_pow(t)
    return w if mode == 1 else v.sub1(w)


def apply_op(op, t):
    if op[0] == "J":
        _, l, mode = op
        return v.J(v.add(l, m_of(mode, t)), t)
    _, a, c, mode, f = op
    ceff = v.add(c, m_of(mode, t))
    return v.phi(a, v.add(v.index(a, v.vmax(t, f)), v.sub1(v.omega_pow(ceff))))


TWO = v.nat(2)


def hier(op, c):
    if not c:
        return op
    if op[0] == "J":
        _, l, mode = op
        if mode == 0:
            return ("J", v.add(l, c), 0)
        return ("L", TWO, v.sub1(c), 0, l)
    _, a, c0, mode, f = op
    if mode == 0:
        return ("L", a, v.add(c0, c), 0, f)
    return ("L", v.add(a, v.ONE), v.sub1(c), 0, v.vmax(f, c0))


def diag(op):
    if op[0] == "J":
        _, l, mode = op
        if mode == 0:
            return ("J", l, 1)
        return ("L", TWO, v.ZERO, 2, l)
    _, a, c0, mode, f = op
    if mode == 0:
        return ("L", a, c0, 1, f)
    return ("L", v.add(a, v.ONE), v.ZERO, 2, v.vmax(f, c0))


def diag_many(op, kappa):
    """Delta^(w^kappa) op for kappa >= 1."""
    if op[0] == "J":
        return ("L", v.add(v.ONE, v.omega_pow(kappa)), v.ZERO, 0, op[1])
    _, a, c0, mode, f = op
    return ("L", v.add(a, v.omega_pow(kappa)), v.ZERO, 0, v.vmax(f, c0))


START = ("J", v.ZERO, 0)


# ---- patterns ---------------------------------------------------------------------------------
def to_blp(s):
    rows, steps = [(0, 1, 2), (0, 1, 2, 3)], [1, 1]
    for i, r in enumerate(s, 3):
        if r[0] == "T":
            rows.append(r[1:] + (i, i + 1)); steps.append(2)
        elif r[0] == "C":
            rows.append((r[1], r[2], i, i + 1)); steps.append(1)
        elif r[0] == "K":
            rows.append(r[1:] + (i, i + 1)); steps.append(3)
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
        elif len(r) == 5 and l == 2 and r[0] >= 3:
            out.append(("T",) + r[:3])
        elif len(r) == 6 and l == 3 and r[0] >= 3:
            out.append(("K",) + r[:4])
        else:
            return None
    return tuple(out)


def parse(seq):
    """roots: a list of nodes.  node = list of items; item = ("child", node) |
    ("unit", forest); forest = list of nodes (limit rows) and markers ("tr", node of
    children).  None if the sequence is not in the class.

    Stack entries: (row index, list, kind, info, tri).  kind "node": info = parent row;
    "unit": info = (x, y); "marker": info = None.  tri is the tuple of the triples of the
    markers above the entry; a row K(x, y, c, a) is a child of row a written on one of
    them, and begins with a pending copy ("copy", triple) of the earlier items of the
    node of that unit."""
    roots = []
    stack = []
    for i, row in enumerate(seq, 3):
        if row[0] in ("N", "K"):
            a = row[1] if row[0] == "N" else row[4]
            items = []
            if a == 0:
                roots.append(items)
                stack = [(i, items, "node", 0, ())]
                continue
            while stack and stack[-1][0] != a:
                stack.pop()
            if not stack:
                return None
            _, lst, kind, info, tri = stack[-1]
            if row[0] == "K":
                if row[1:4] not in tri:
                    return None
                items.append(("copy", row[1:4]))
            if kind == "unit":
                lst.append(items)
            else:
                lst.append(("child", items))
            stack.append((i, items, "node", a, tri))
        elif row[0] == "C":
            _, x, y = row
            while stack and stack[-1][0] != y:
                stack.pop()
            if not stack or stack[-1][2] != "node" or x == 0 or stack[-1][3] != x:
                return None
            forest = []
            stack[-1][1].append(("unit", forest))
            stack.append((i, forest, "unit", (x, y), stack[-1][4]))
        elif row[0] == "T":
            _, x, y, c = row
            while stack and stack[-1][0] != c:
                stack.pop()
            if not stack or stack[-1][2] != "unit" or stack[-1][3] != (x, y):
                return None
            kids = []
            stack[-1][1].append(("tr", kids, (x, y, c)))
            stack.append((i, kids, "marker", None, stack[-1][4] + ((x, y, c),)))
        else:
            return None
    return roots


class Unsupported(Exception):
    """The operator of a marker whose children contain a pending copy depends on its
    argument through its level; only its value at the node is computed here."""


def has_copy(items, tri):
    """A pending copy that reads the node of the unit with this triple."""
    for it in items:
        if it[0] == "copy":
            if it[1] == tri:
                return True
        elif it[0] == "child":
            if has_copy(it[1], tri):
                return True
        else:
            for el in it[1]:
                if has_copy(el[1] if is_marker(el) else el, tri):
                    return True
    return False


def is_marker(el):
    return isinstance(el, tuple) and len(el) == 3 and el[0] == "tr"


def t_items(items, ctx=None):
    """Value of the items of a node.  ctx: for the triple of each marker above, the value
    that a pending copy on that triple stands for -- the value of the earlier items of the
    node of that unit."""
    ctx = ctx or {}
    t = v.ZERO
    for item in items:
        if item[0] == "copy":
            t = v.add(t, ctx[item[1]])
        elif item[0] == "child":
            t = v.add(t, v.omega_pow(t_items(item[1], ctx)))
        else:
            op, dep = START, False
            for el in item[1]:
                if dep:
                    raise Unsupported
                if is_marker(el):
                    kappa = t_items(el[1], {**ctx, el[2]: t})
                    op = diag(op) if not kappa else diag_many(op, kappa)
                    dep = has_copy(el[1], el[2])
                else:
                    op = hier(op, v.omega_pow(t_items(el, ctx)))
            t = apply_op(op, t)
    return t


def V4(seq):
    """The value, None outside the class, "?" where the closed forms do not reach."""
    roots = parse(seq)
    if roots is None:
        return None
    out = v.ZERO
    try:
        for items in roots:
            out = v.add(out, v.omega_pow(t_items(items)))
    except Unsupported:
        return "?"
    return out


# ---- the check --------------------------------------------------------------------------------
def check(s, mmax=2) -> str:
    p, val = to_blp(s), V4(s)
    if val == "?":
        return "not evaluated"
    c = B.case(p)
    if c == "successor":
        w = V4(s[:-1])
        if w == "?":
            return "not evaluated"
        return "ok" if v.cmp(v.add(w, v.ONE), val) == 0 else "successor: value"
    if c == "limit":
        prev = None
        for m in range(mmax + 1):
            e = from_blp(B.E(p, m))
            ve = V4(e) if e is not None else None
            if ve is None:
                return "limit: term leaves the class"
            if ve == "?":
                return "not evaluated"
            if (prev is not None and not v.lt(prev, ve)) or not v.lt(ve, val):
                return "limit: values"
            prev = ve
        return "ok"
    if c == "M":
        e = from_blp(B.M(p))
        ve = V4(e) if e is not None else None
        if ve is None:
            return "transient: result leaves the class"
        if ve == "?":
            return "not evaluated"
        return "ok" if v.cmp(ve, val) == 0 else "transient: value"
    if c == "del":
        w = V4(s[:-1])
        if w == "?":
            return "not evaluated"
        return "ok" if v.cmp(w, val) == 0 else "not copyable: value"
    return "other"


def has_marker_child(roots):
    def node(items):
        for it in items:
            if it[0] == "copy":
                continue
            if it[0] == "child":
                if node(it[1]):
                    return True
            else:
                for el in it[1]:
                    if is_marker(el):
                        if el[1]:
                            return True
                    elif node(el):
                        return True
        return False
    return any(node(r) for r in roots)


def options(i):
    yield ("N", 0)
    for a in range(3, i):
        yield ("N", a)
    for x, y in itertools.combinations(range(3, i), 2):
        yield ("C", x, y)
    for q in itertools.combinations(range(3, i), 3):
        yield ("T",) + q
    for q in itertools.combinations(range(3, i), 4):
        yield ("K",) + q


def patterns(max_rows, with_k=True):
    """Patterns of the class in which some marker has a child (with or without K rows)."""
    stack = [()]
    while stack:
        s = stack.pop()
        if s and has_marker_child(parse(s)):
            yield s
        if len(s) < max_rows:
            for r in options(len(s) + 3):
                if r[0] == "K" and not with_k:
                    continue
                t = s + (r,)
                if parse(t) is not None:
                    stack.append(t)


def facts(max_rows=8, with_k=True):
    res = collections.Counter()
    bad = {}
    for s in patterns(max_rows, with_k):
        tag = check(s)
        res[tag] += 1
        if tag not in ("ok", "not evaluated"):
            bad.setdefault(tag, s)
    return {"patterns in which a marker has a child (<= %d rows)" % max_rows: sum(res.values()),
            "consistent with Qi's operations": res["ok"],
            "not evaluated (operator with a level depending on its argument)": res["not evaluated"],
            "failures": {k: n for k, n in res.items() if k not in ("ok", "not evaluated")}}, bad


def agreement_with_level3(max_rows=8):
    """On patterns without marker children the valuation is that of level3.py."""
    n = bad = 0
    for s in L3.patterns(max_rows):
        n += 1
        bad += V4(s) == "?" or v.cmp(V4(s), v.of_veb(L3.V3(s))) != 0
    return {"patterns with a transfer row (<= %d rows)" % max_rows: n, "V4 differs from V3": bad}


# ---- named patterns ------------------------------------------------------------------------
N0 = ("N", 0)
THETA_OMEGA = (N0, ("N", 3), ("C", 3, 4), ("T", 3, 4, 5), ("N", 6))


def tower(n):
    """G_1 = Theta_omega; G_(n+1): the child of the marker carries a unit whose marker has a
    child, and so on.  Values phi(w,0), phi(phi(w,0),0), ..."""
    s = THETA_OMEGA
    for _ in range(n - 1):
        i = len(s) + 2
        s = s + (("C", s[-1][1], i), ("T", s[-1][1], i, i + 1), ("N", i + 2))
    return s


NAMED = {
    "Theta_omega = N(0) N(3) C(3,4) T(3,4,5) N(6): marker with a leaf child": THETA_OMEGA,
    "... N(6) N(5): that marker, then a leaf limit row": THETA_OMEGA + (("N", 5),),
    "... N(6) T(3,4,5) N(5): that marker, a marker, a leaf limit row":
        THETA_OMEGA + (("T", 3, 4, 5), ("N", 5)),
    "... N(6) N(6): marker with two leaf children": THETA_OMEGA + (("N", 6),),
    "... N(6) N(7): marker with a child with a child": THETA_OMEGA + (("N", 7),),
    "... N(6) C(6,7) N(8): the child of the marker carries p_ep's unit":
        THETA_OMEGA + (("C", 6, 7), ("N", 8)),
    "tower 2": tower(2), "tower 3": tower(3), "tower 4": tower(4),
}


def show(x):
    return x if x in (None, "?") else v.show(x)


def named_values():
    return {name: {"rows": len(s) + 2, "value": show(V4(s)), "check": check(s)}
            for name, s in NAMED.items()}


def relocated(X, mmax=2):
    """Sigma[X] = X C(2, y): its end pattern, and the values of the first terms of the
    fundamental sequence of the end pattern (each followed to a successor or limit row)."""
    import base_rows as br
    import relocate as R
    end, k = br.chain_end(R.sigma_of(X))
    s = from_blp(end)
    out = {"value of the forest before the last root": show(V4(X[:-1])),
           "transient steps": k, "end pattern": [list(r) for r in s] if s else None,
           "value of the end pattern": show(V4(s)) if s else None, "terms": []}
    if B.case(end) == "limit":
        for m in range(mmax + 1):
            e, kk = br.chain_end(B.E(end, m), 400)
            se = from_blp(e)
            out["terms"].append({"m": m, "rows": B.length(e),
                                 "value": show(V4(se)) if se else None,
                                 "check": check(se) if se else None})
    return out


RELOCATED = {
    "X- = omega  (Sigma_omega)": (N0, ("N", 3), N0),
    "X- = omega + 1  (LU-A-C9)": (N0, ("N", 3), N0, N0),
    "X- = omega^2": (N0, ("N", 3), ("N", 3), N0),
    "X- = omega^omega": (N0, ("N", 3), ("N", 4), N0),
    "X- = p_ep (epsilon_0)": (N0, ("N", 3), ("C", 3, 4), ("N", 5), N0),
}


def relocated_facts():
    return {name: relocated(X) for name, X in RELOCATED.items()}


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    f, bad = facts(n)
    f0, bad0 = facts(n, with_k=False)
    json.dump({"what": "marker forests against Qi's operations",
               "check, rows N, C, T": f0, "check, with K rows": f,
               "first failures": {k: [list(r) for r in s] for k, s in {**bad0, **bad}.items()},
               "agreement with level3": agreement_with_level3(7),
               "named": named_values(), "relocated base": relocated_facts()}, sys.stdout, indent=1)
