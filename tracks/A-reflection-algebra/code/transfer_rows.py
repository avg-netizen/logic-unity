"""A-R13.  Transfer rows: five-entry rows of step 2.

A row T(x, y, c) = (x, y, c, i, i+1)/2 with 3 <= x < y < c < i is an embedding with critical
point at the cardinal of row x sending it to that of row c, and row y to the row's own
index.  Rule (notes/A-R13.md, Lemma M'): as the LAST row of a pattern it is transient and M
replaces it by a copy of rows y..c-1 in which references to x become c and references >= y
are shifted so that the copy of row y lands on the row's index -- or the pattern is not
copyable and the row is deleted.

Compare a continuation row C(x, y): copy rows y..i-1 with x -> y.  A continuation row hangs
the copy under the START of the block; a transfer row hangs it under the row just AFTER the
block.

This file checks the rule against the general implementation (blp.py) on every unit forest
up to a size bound, and records what the row does to the rank when the result is again a
unit forest.
"""
from __future__ import annotations

import itertools
import json
import sys

import blp as B
import eps_ord as eo
import mixed as mx
import units as un


def predicted(seq, x, y, c):
    i = len(seq) + 3
    sh = i - y
    f = lambda e: c if e == x else (e + sh if e >= y else e)
    return seq + tuple(mx.remap(r, f) for r in seq[y - 3:c - 3])


def rule_check(max_rows):
    tested = transient = agree = deleted = 0
    for n in range(3, max_rows + 1):
        for term in un.forests_of_size(n):
            seq = un.flatten(term)
            i = len(seq) + 3
            p = mx.to_blp(seq)
            for c in range(4, i):
                for (x, y) in itertools.combinations(range(3, c), 2):
                    q = (p[0] + ((x, y, c, i, i + 1),), p[1] + (2,))
                    if not B.is_blp(q):
                        continue
                    tested += 1
                    if B.case(q) != "M":
                        deleted += B.case(q) == "del"
                        continue
                    transient += 1
                    agree += mx.from_blp(B.M(q)) == predicted(seq, x, y, c)
    return {"rows tested": tested, "transient": transient, "M equals the predicted copy": agree,
            "not copyable": deleted}


def effect(seq, x, y, c):
    """Ranks before and after appending T(x, y, c), when both are unit forests."""
    before = un.parse(seq)
    after = un.parse(predicted(seq, x, y, c))
    return (eo.show(un.V(before)), eo.show(un.V(after)) if after is not None else None)


P_EP = un.P_EP
EPS_EPS0 = (("N", 0), ("N", 3), ("C", 3, 4), ("N", 5), ("C", 5, 6), ("N", 7))

EXAMPLES = {
    "p_ep, own triple (3,4,5)": (P_EP, 3, 4, 5),
    "p_ep with a child before the unit, own triple": ((("N", 0), ("N", 3), ("N", 4), ("C", 3, 4), ("N", 6)), 3, 4, 6),
    "rank e_(e_0), own triple of the outer unit (3,4,5)": (EPS_EPS0, 3, 4, 5),
    "rank e_(e_0), own triple of the inner unit (5,6,7)": (EPS_EPS0, 5, 6, 7),
    "rank e_(e_0), crossing triple (3,4,7)": (EPS_EPS0, 3, 4, 7),
}


if __name__ == "__main__":
    out = {"what": "transfer rows (x, y, c, i, i+1)/2",
           "rule against blp.py (unit forests <= 7 rows)": rule_check(7),
           "effect on the rank": {k: effect(*v) for k, v in EXAMPLES.items()}}
    json.dump(out, sys.stdout, indent=1)
    print()
