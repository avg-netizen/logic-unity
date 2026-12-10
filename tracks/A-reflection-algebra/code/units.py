"""A-R09.  Unit forests: continuation rows with limit rows over them, and their ranks.

A *unit forest* is a forest in which every node carries a list of items, each either a
child node or a *unit*: a continuation row C(x, y) at the node y (x the parent of y)
followed by a forest L of limit rows over it (rows N(row of C), and N(row) for rows of L,
depth first; L may be empty).  Qi's p_ep is the root-child pair with one unit whose L is a
single row.

Valuation (notes/A-R09.md):  t(y) is computed by reading the items of y from left to right,
    child c:        t := t + w^t(c)
    unit with L:    t := J_(o(L))(t),   J_0(t) = t + w^t,  J_(l+1) = w-fold iterate of J_l,
                                         J_l = sup at limits; so J_l = g iterated w^l times,
and V = sum over the roots of w^t(root).  Theorem J: Qi's rank of the pattern is V.

Checked here on every unit forest up to a size bound: the three rules of mixed.py stay
inside the class and V behaves as the proof requires (successor: +1; transient: equal;
limit: the terms E(m) increase strictly and stay below V).
"""
from __future__ import annotations

import itertools
import json
import sys

import eps_ord as eo
import forest_rank as fr
import mixed
import qi_patterns as qp


# ---- terms -----------------------------------------------------------------------------
# node = tuple of items; item = ("child", node) | ("unit", limit_roots), where limit_roots
# is a tuple of nodes: the limit rows pointing at the continuation row, each again a node
# (its children are limit rows below it; it may carry units of its own).
def flatten(roots):
    rows = []

    def emit(parent_row, items):
        y = len(rows) + 3
        rows.append(("N", parent_row))
        for kind, body in items:
            if kind == "child":
                emit(y, body)
            else:
                assert parent_row, "a unit needs a parent of its node"
                c = len(rows) + 3
                rows.append(("C", parent_row, y))
                for limit_root in body:
                    emit(c, limit_root)
    for items in roots:
        emit(0, items)
    return tuple(rows)


def parse(seq):
    """Inverse of flatten; None if seq is not a (nested) unit forest."""
    roots = []
    stack = []                 # (row, items list or limit-root list, parent row, is_C)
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
        else:
            _, x, y = row
            while stack and stack[-1][0] != y:
                stack.pop()
            if not stack or stack[-1][3] or stack[-1][2] != x or x == 0:
                return None
            limit_roots = []
            stack[-1][1].append(("unit", limit_roots))
            stack.append((i, limit_roots, y, True))

    def freeze(items):
        return tuple((k, freeze(b)) if k == "child" else (k, tuple(freeze(r) for r in b)) for k, b in items)
    return tuple(freeze(r) for r in roots)


# ---- valuation -------------------------------------------------------------------------
def t_value(items):
    t = eo.ZERO
    for kind, body in items:
        if kind == "child":
            t = eo.add(t, eo.omega_pow(t_value(body)))
        else:
            t = eo.J(V(body), t)
    return t


def V(roots):
    out = eo.ZERO
    for items in roots:
        out = eo.add(out, eo.omega_pow(t_value(items)))
    return out


def nested(roots) -> bool:
    """Does some limit forest contain a unit?"""
    def has_unit(items):
        return any(k == "unit" or has_unit(b) for k, b in items)

    def walk(items):
        for k, b in items:
            if k == "child":
                if walk(b):
                    return True
            elif any(has_unit(r) or walk(r) for r in b):
                return True
        return False
    return any(walk(r) for r in roots)


# ---- enumeration -----------------------------------------------------------------------
def nodes_of_size(n, has_parent):
    """All item lists using exactly n rows below the node's own row."""
    if n == 0:
        yield ()
        return
    for k in range(1, n + 1):                      # size of the first item
        firsts = [("child", b) for b in nodes_of_size(k - 1, True)]
        if has_parent:
            firsts += [("unit", f) for f in forests_of_size(k - 1, True)]
        for first in firsts:
            for rest in nodes_of_size(n - k, has_parent):
                yield (first,) + rest


def forests_of_size(n, has_parent=False):
    if n == 0:
        yield ()
        return
    for k in range(1, n + 1):
        for first in nodes_of_size(k - 1, has_parent):
            for rest in forests_of_size(n - k, has_parent):
                yield (first,) + rest


def theorem_J_facts(max_rows, mmax=2):
    total = with_units = nest_count = 0
    kinds = {"successor": 0, "limit": 0, "M": 0}
    for n in range(1, max_rows + 1):
        for term in forests_of_size(n):
            s = flatten(term)
            assert parse(s) == term, term
            total += 1
            if not any(r[0] == "C" for r in s):
                continue
            with_units += 1
            nest_count += nested(term)
            st = mixed.step(s)
            kinds[st[0]] += 1
            v = V(term)
            if st[0] == "successor":
                t2 = parse(st[1])
                assert t2 is not None and eo.cmp(eo.add(V(t2), eo.ONE), v) == 0, s
            elif st[0] == "M":
                t2 = parse(st[1])
                assert t2 is not None and eo.cmp(V(t2), v) == 0, s
            else:
                vals = []
                for m in range(mmax + 1):
                    t2 = parse(st[1](m))
                    assert t2 is not None, (s, m)
                    vals.append(V(t2))
                assert all(eo.lt(a, b) for a, b in zip(vals, vals[1:])) and eo.lt(vals[-1], v), s
    return {"unit forests": total, "with a continuation row": with_units,
            "with a unit inside a limit forest": nest_count, "by last-row rule": kinds}


# ---- named values ----------------------------------------------------------------------
def from_rows(*rows):
    t = parse(tuple(rows))
    assert t is not None
    return t


P_EP = (("N", 0), ("N", 3), ("C", 3, 4), ("N", 5))
EXAMPLES = {
    "p_ep": P_EP,
    "p_ep + root": P_EP + (("N", 0),),
    "p_ep, then a child of the root": P_EP + (("N", 3),),
    "the same, then p_ep again": P_EP + (("N", 3), ("N", 0), ("N", 8), ("C", 8, 9), ("N", 10)),
    "p_ep, then a child of node 2": P_EP + (("N", 4),),
    "p_ep, then the continuation row again": P_EP + (("C", 3, 4),),
    "p_ep, then a second unit": P_EP + (("C", 3, 4), ("N", 7)),
    "two limit rows over one continuation row": (("N", 0), ("N", 3), ("C", 3, 4), ("N", 5), ("N", 5)),
    "three limit rows": (("N", 0), ("N", 3), ("C", 3, 4), ("N", 5), ("N", 5), ("N", 5)),
    "a limit row with a child": (("N", 0), ("N", 3), ("C", 3, 4), ("N", 5), ("N", 6)),
    "a chain of three limit rows": (("N", 0), ("N", 3), ("C", 3, 4), ("N", 5), ("N", 6), ("N", 7)),
    "a unit inside the limit forest": (("N", 0), ("N", 3), ("C", 3, 4), ("N", 5), ("N", 6), ("C", 6, 7), ("N", 8)),
    "the same, two levels": (("N", 0), ("N", 3), ("C", 3, 4), ("N", 5), ("N", 6), ("C", 6, 7), ("N", 8), ("N", 9),
                             ("C", 9, 10), ("N", 11)),
}


def examples():
    out = {}
    for name, rows in EXAMPLES.items():
        import blp as B
        assert mixed.rules_agree(rows)
        out[name] = {"rows": " ".join(r[0] + "(" + ",".join(map(str, r[1:])) + ")" for r in rows),
                     "rank": eo.show(V(from_rows(*rows)))}
    return out


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    out = {"what": "unit forests: ranks above epsilon_0 (Theorem J)",
           "facts (<= %d rows)" % n: theorem_J_facts(n),
           "examples": examples()}
    json.dump(out, sys.stdout, indent=1)
    print()
