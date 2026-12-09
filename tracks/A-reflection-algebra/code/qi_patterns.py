"""A-R03.  Qi's canonical basic Laver patterns against Carlson's order-1 patterns.

Source: Renrui Qi, "Notes on Laver tables" (arXiv 2501.06733; local copy in
logic-lineages/collected-papers/text/2025-notes-laver-tables.txt), Definitions 2.6, 2.12,
2.16, 3.11, 3.12, 3.14 and Lemma 3.15.

Part 1 (dictionary).  Qi codes an ordinal g < epsilon_0 by a "pattern sequence"
ps(g) = (u_1..u_k), 0 <= u_i < i.  Read u_i as a parent pointer (0 = no parent): this is a
finite forest listed in depth-first order, i.e. a pattern of order 1 in Carlson's sense.
`layout` computes the pointwise least exact realization of such a forest in pure R_1 at
positive ordinals.  Theorem D (proved in notes/A-R03.md) says that for ps(g) the s-th
root sits at P(g_1 + .. + g_(s-1) part) + w^(g_s) and the top is P(g), Carlson's principal
sum; so  w^g  together with the copy of ps(g) fills exactly the interval [w^g, lh(w^g)].
Here that is checked on every ordinal up to a size bound.

Part 2 (fundamental sequences).  Qi's canonical blp p_g is built from ps(g); his operation
E(m), defined from application of embeddings ("Copied"), satisfies p_g.E(m) = p_(g[2^m])
(his Lemma 3.15).  Here the blp operations are implemented from the definitions and the
lemma is checked.

All checks are finite and exact.  That lh is the R_1 endpoint is an external theorem.
"""
from __future__ import annotations

import json
import sys
from functools import lru_cache

import r1
from r1 import ZERO, ONE, add, power, P, endpoint, e_star, round_up, resembles


# ---------------------------------------------------------------------------------------
# Part 1
@lru_cache(maxsize=None)
def ps(a):
    """Qi's Definition 3.12."""
    if not a:
        return ()
    e, c = a[-1]
    beta = a[:-1] + (((e, c - 1),) if c > 1 else ())
    A = ps(beta)
    if not e:
        return A + (0,)
    shift = len(A) + 1
    return A + (0,) + tuple(t + shift for t in ps(e))


def forest_of(seq):
    """Parent-pointer sequence (1-based nodes, 0 = root) -> list of trees; a tree is the
    list of its child trees.  Requires depth-first order."""
    nodes = {0: []}
    for i, u in enumerate(seq, 1):
        nodes[i] = []
        nodes[u].append(nodes[i])
    return nodes[0]


def is_depth_first(seq) -> bool:
    """Descendants of each node form an interval right after it."""
    stack = [0]
    for i, u in enumerate(seq, 1):
        while stack and stack[-1] != u:
            stack.pop()
        if not stack:
            return False
        stack.append(i)
    return True


def layout(forest, lo):
    """Pointwise least exact R_1 realization of a forest by ordinals >= lo.
    Returns (ordinals in depth-first order, top)."""
    out = []
    cur = lo
    top = ZERO
    for children in forest:
        offs, D = layout(children, ONE) if children else ([], ZERO)
        xi = round_up(cur, e_star(D))
        out.append(xi)
        out.extend(add(xi, d) for d in offs)
        top = add(xi, D)
        cur = add(endpoint(xi), ONE)
    return out, top


def exact(seq, ords) -> bool:
    """ords[i] <=_1 ords[j] iff node i+1 is an ancestor-or-self of node j+1; increasing."""
    k = len(seq)
    if any(ords[i] >= ords[i + 1] for i in range(k - 1)):
        return False
    anc = [set() for _ in range(k + 1)]
    for i, u in enumerate(seq, 1):
        anc[i] = anc[u] | {i}
    for i in range(1, k + 1):
        for j in range(i, k + 1):
            if resembles(ords[i - 1], ords[j - 1]) != (i in anc[j]):
                return False
    return True


def theorem_D_holds(g) -> bool:
    """Roots of layout(ps(g), 1) are at P(prefix) + w^(g_s); the top is P(g); and the
    realization is exact."""
    seq = ps(g)
    ords, top = layout(forest_of(seq), ONE)
    if top != P(g) or not exact(seq, ords):
        return False
    # expanded summands of g
    summands = [e for e, c in g for _ in range(c)]
    roots = [ords[i] for i, u in enumerate(seq) if u == 0]
    prefix = ZERO
    for e, root in zip(summands, roots):
        if root != add(P(prefix), power(e)):
            return False
        prefix = add(prefix, power(e))
    # the pattern of w^g: root w^g with the copy of ps(g) above it reaches exactly lh(w^g)
    w = power(g)
    return add(w, top) == endpoint(w) and all(resembles(w, add(w, d)) for d in ords)


# ---------------------------------------------------------------------------------------
# Part 2: basic Laver patterns (rows are 1-based in the paper; stored 0-based here)
def blp_of(seq):
    """Qi's Definition 3.14: canonical blp from a pattern sequence."""
    rows = [(0, 1, 2), (0, 1, 2, 3)]
    steps = [1, 1]
    for i, t in enumerate(seq, 1):
        if t == 0:
            rows.append((0, 1, 2, i + 2, i + 3))
            steps.append(2)
        else:
            rows.append((0, 1, 2, t + 2, i + 2, i + 3))
            steps.append(3)
    return tuple(rows), tuple(steps)


def ap(s, t, l):
    """Qi's partial application of row t (step l) to row s; None if undefined."""
    if len(t) < l + 2 or t[-l - 2] <= 0:
        return None
    lim = t[-l - 1]
    a = t[-l - 2]
    out = []
    for x in s:
        if x > lim:
            return None
        if x < t[0]:
            out.append(x)
        elif x < a:
            if x not in t:
                return None
            out.append(t[t.index(x) + l])
        else:
            out.append(t[-2] + x - a)
    return tuple(out)


def copied(p):
    rows, steps = p
    n = len(rows)
    if n == 2:
        return None
    t, l = rows[-1], steps[-1]
    if len(t) < l + 2:
        return None
    a, b = t[-l - 2], t[-l - 1] - 1
    new_rows, new_steps = list(rows[:-1]), list(steps[:-1])
    for i in range(a, b + 1):
        r = ap(rows[i - 1], t, l)
        if r is None:
            return None
        new_rows.append(r)
        new_steps.append(steps[i - 1])
    return tuple(new_rows), tuple(new_steps)


def delete(p):
    return p[0][:-1], p[1][:-1]


def E(p, m: int):
    """Qi's Definition 2.16, for p of limit or successor type."""
    a = p[0][-1][-3]
    q = delete(p)
    for _ in range(m):
        n1 = len(q[0])
        q = copied((q[0] + ((a, n1 + 1, n1 + 2),), q[1] + (1,)))
        assert q is not None
    return q


def lemma_3_15_holds(g, m_max: int = 3) -> bool:
    p = blp_of(ps(g))
    if g[-1][0] == ZERO:                         # successor: p.del = p_(g-1)
        pred = g[:-1] + (((ZERO, g[-1][1] - 1),) if g[-1][1] > 1 else ())
        return delete(p) == blp_of(ps(pred))
    return all(E(p, m) == blp_of(ps(r1.fundamental(g, 2 ** m))) for m in range(m_max + 1))


# ---------------------------------------------------------------------------------------
def main(max_size: int = 8, e_size: int = 6):
    U = r1.universe(max_size)
    # P strictly increasing; e_star is its least inverse
    p_incr = all(P(U[i]) < P(U[i + 1]) for i in range(len(U) - 1))
    small = r1.universe(e_size)
    e_ok = all(P(e_star(D)) >= D for D in U) and all(
        all(P(x) < D for x in small if x < e_star(D)) for D in small)
    depth_first = all(is_depth_first(ps(g)) for g in U)
    thmD = [g for g in U if g and not theorem_D_holds(g)]
    lem315 = [g for g in small if g and not lemma_3_15_holds(g)]

    examples = {}
    for name, g in [("1", r1.nat(1)), ("2", r1.nat(2)), ("w", r1.OMEGA), ("w+1", add(r1.OMEGA, ONE)),
                    ("w*2", power(ONE, 2)), ("w^2", power(r1.nat(2))), ("w^w", power(r1.OMEGA)),
                    ("w^w + w", add(power(r1.OMEGA), r1.OMEGA)), ("w^(w^w)", power(power(r1.OMEGA)))]:
        seq = ps(g)
        ords, top = layout(forest_of(seq), ONE)
        examples[name] = {"ps": list(seq), "R1 realization": [r1.show(x) for x in ords],
                          "top": r1.show(top), "P(g)": r1.show(P(g)),
                          "lh(w^g)": r1.show(endpoint(power(g)))}

    out = {
        "what": "Qi's pattern sequences as order-1 patterns in R_1; his Lemma 3.15 re-checked",
        "ordinals_checked_theorem_D": len(U) - 1,
        "max_unary_tree_size": max_size,
        "P_strictly_increasing_on_universe": p_incr,
        "e_star_is_least_inverse_of_P": e_ok,
        "ps_is_depth_first_forest": depth_first,
        "theorem_D_failures": [r1.show(g) for g in thmD],
        "ordinals_checked_lemma_3_15": len(small) - 1,
        "lemma_3_15_failures": [r1.show(g) for g in lem315],
        "examples": examples,
    }
    json.dump(out, sys.stdout, indent=1)
    print()


if __name__ == "__main__":
    main(*[int(x) for x in sys.argv[1:3]])
