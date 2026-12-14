"""Forest-level checks for I1-WQO-COVERINGS-draft.md (bounded, exact).

(1) The inductive `Emb` of lean/LogicUnity/CrossRepo/PatternCoverings.lean (nil / split /
    root) coincides with the 'kruskal' mode of i1_wqo_coverings.forest_rel (increasing
    injection of nodes preserving and reflecting ancestry) on all forests <= N nodes.
(2) Carlson's order-1 covering ('fcover', ancestry preserved forward only) is rank-monotone:
    o(x) <= o(y), on all pairs <= N nodes.
(3) Decomposition of fcover: o increases when ancestry is added to a depth-first forest on
    the same listing (x, x' same size, anc(x) subset anc(x')).

    python3 i1_wqo_forest_checks.py N
"""
import sys
from functools import lru_cache

import forest_rank as fr
from i1_wqo_coverings import forest_rel, anc


def nested(seq):
    kids = {0: []}
    for i, u in enumerate(seq, 1):
        kids[i] = []
        kids[u].append(i)

    def go(v):
        return tuple(go(c) for c in kids[v])
    return go(0)


@lru_cache(maxsize=None)
def emb(x, y):
    if not x:
        return True
    if not y:
        return False
    j, d = y[:-1], y[-1]
    if emb(x[:-1], j) and emb(x[-1], d):
        return True
    return any(emb(x[:s], j) and emb(x[s:], d) for s in range(len(x) + 1))


def main(N):
    F = [s for k in range(N + 1) for s in fr.forests(k)]
    O = {s: fr.o(s) for s in F}
    agree = disagree = fc = fcbad = 0
    for x in F:
        for y in F:
            if len(x) > len(y):
                continue
            k = forest_rel(x, y, "kruskal")
            e = emb(nested(x), nested(y))
            if k == e:
                agree += 1
            else:
                disagree += 1
            if forest_rel(x, y, "fcover"):
                fc += 1
                fcbad += not (O[x] <= O[y])
    add_pairs = add_bad = 0
    for x in F:
        Ax = anc(x)
        for y in F:
            if len(y) != len(x) or x == y:
                continue
            Ay = anc(y)
            if all(Ax[i] <= Ay[i] for i in Ax):
                add_pairs += 1
                add_bad += not (O[x] <= O[y])
    print({"forests": len(F), "Emb == kruskal": (agree, disagree),
           "fcover pairs": fc, "fcover rank violations": fcbad,
           "ancestry-extension pairs": add_pairs, "violations": add_bad})


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 6)
