"""A-R11.  A quick look past unit forests: one row of a new shape on top of small patterns.

For a pattern p and a row of any shape appended to it, follow Qi's recursion while it is
transient (M) or not copyable (del).  If the chain reaches a mixed sequence that is a unit
forest, Theorem J gives the rank.  This finds rows that are not node or continuation rows
but still land in the class -- in particular a five-entry row of step 2 that adds one level
of nesting of units inside limit forests.

Runs in well under a second.  It is a lead for LU-A-Q11, not a theorem about these rows.
"""
from __future__ import annotations

import itertools
import json
import sys

import blp as B
import eps_ord as eo
import mixed as mx
import units as un


def reduce_to_unit_forest(p, max_steps=400, max_rows=120):
    """(mixed sequence, value) if the transient chain from p reaches a unit forest."""
    for _ in range(max_steps):
        s = mx.from_blp(p)
        if s is not None:
            term = un.parse(s)
            return (s, un.V(term)) if term is not None else (s, None)
        c = B.case(p)
        if c == "M":
            p = B.M(p)
            if B.length(p) > max_rows:
                return None, None
        elif c == "del":
            p = B.delete(p)
        else:
            return None, None
    return None, None


def rows_at(i, maxlen=6):
    out = []
    for k in range(1, maxlen - 1):
        for pre in itertools.combinations(range(i), k):
            s = pre + (i, i + 1)
            n = len(s)
            steps = [(n - 1) // 2] if n % 2 else ([1] if n == 4 else [n // 2, n // 2 - 1])
            out += [(s, l) for l in steps]
    return out


EPS_EPS0 = (("N", 0), ("N", 3), ("C", 3, 4), ("N", 5), ("C", 5, 6), ("N", 7))
NEST_ROW = ((3, 4, 7, 9, 10), 2)


def new_shape_rows(base):
    p = mx.to_blp(base)
    n = B.length(p)
    _, v0 = reduce_to_unit_forest(p)
    out = []
    for (s, l) in rows_at(n + 1):
        q = (p[0] + (s,), p[1] + (l,))
        if not B.is_blp(q) or mx.from_blp(q) is not None:
            continue
        seq, v = reduce_to_unit_forest(q)
        if v is not None and eo.lt(v0, v):
            out.append({"row": list(s), "step": l, "rank": eo.show(v)})
    return eo.show(v0), sorted(out, key=lambda d: d["rank"])


def nest_row_facts():
    p = mx.to_blp(EPS_EPS0)
    q = (p[0] + (NEST_ROW[0],), p[1] + (NEST_ROW[1],))
    seq, v = reduce_to_unit_forest(q)
    n = B.length(q)
    lim = (q[0] + ((0, 1, 2, n, n + 1, n + 2),), q[1] + (3,))
    e0, e1 = B.E(lim, 0), B.E(lim, 1)
    _, v_e0 = reduce_to_unit_forest(e0)
    seq1, v_e1 = reduce_to_unit_forest(e1)
    return {"base": "N(0) N(3) C(3,4) N(5) C(5,6) N(7), rank e_(e_0)",
            "row": "(3,4,7,9,10)/2",
            "reduces to": " ".join(r[0] + "(" + ",".join(map(str, r[1:])) + ")" for r in seq),
            "rank": eo.show(v),
            "limit row over it: type": B.case(lim),
            "E(0) rank": eo.show(v_e0),
            "E(1) reaches a unit forest by transient steps": v_e1 is not None}


if __name__ == "__main__":
    v0, rows = new_shape_rows(un.P_EP)
    v1, rows1 = new_shape_rows(EPS_EPS0)
    json.dump({"what": "rows of new shapes that reduce to unit forests",
               "on p_ep (rank %s)" % v0: rows,
               "on the pattern of rank %s" % v1: rows1,
               "the nesting row": nest_row_facts()}, sys.stdout, indent=1)
    print()
