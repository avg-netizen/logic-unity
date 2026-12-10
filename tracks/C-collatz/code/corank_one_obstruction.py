"""Exact calibrations for the corank-one mixed-rank theorem (C-R21).

Run from the repository root:
    python3 -B tracks/C-collatz/code/corank_one_obstruction.py

The finite-field census is a calibration, not a proof over the reals.  The
characteristic-free proof is in notes/C-R21.md.  Only the standard library is used.
"""

from collections import Counter
from fractions import Fraction
import json


def binary_rank(matrix, n):
    rows = [(matrix >> (n * i)) & ((1 << n) - 1) for i in range(n)]
    rank = 0
    for col in range(n):
        pivot = next((i for i in range(rank, n) if rows[i] & (1 << col)), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        for i in range(n):
            if i != rank and rows[i] & (1 << col):
                rows[i] ^= rows[rank]
        rank += 1
    return rank


def binary_product(a, b, n):
    mask = (1 << n) - 1
    rows_b = [(b >> (n * k)) & mask for k in range(n)]
    answer = 0
    for i in range(n):
        row_a = (a >> (n * i)) & mask
        row = 0
        for k in range(n):
            if row_a & (1 << k):
                row ^= rows_b[k]
        answer |= row << (n * i)
    return answer


def census(n):
    """Enumerate every five-tuple of corank-one matrices over F_2.

    Product-indexed preimages only prune by equations being tested.  Thus every
    tuple satisfying all six radix equations and stable rank(F^2) is counted.
    """
    size = 1 << (n * n)
    ranks = [binary_rank(m, n) for m in range(size)]
    matrices = [m for m in range(size) if ranks[m] == n - 1]
    multiply = [[binary_product(a, b, n) for b in range(size)] for a in range(size)]
    counts = Counter()
    stable_f = 0
    for f in matrices:
        if ranks[multiply[f][f]] != n - 1:
            continue
        stable_f += 1
        preimages = {}
        for matrix in matrices:
            preimages.setdefault(multiply[f][matrix], []).append(matrix)
        for a in matrices:
            if multiply[f][a] != multiply[a][f]:
                continue
            for t in matrices:
                for b in preimages.get(multiply[a][t], ()):
                    if multiply[b][t] != multiply[t][a]:
                        continue
                    for c in preimages.get(multiply[b][f], ()):
                        if multiply[c][f] != multiply[t][b]:
                            continue
                        if multiply[t][c] != multiply[c][t]:
                            continue
                        fc = ranks[multiply[f][c]]
                        ta = ranks[multiply[t][a]]
                        assert fc == ta, (n, f, t, a, b, c, fc, ta)
                        counts[(fc, ta)] += 1
    return {
        "dimension": n,
        "field": "F_2",
        "corank_one_matrices": len(matrices),
        "stable_first_matrices": stable_f,
        "radix_tuples_with_stable_first_rank": sum(counts.values()),
        "mixed_rank_counts": [
            {"rank_FC": fc, "rank_TA": ta, "count": count}
            for (fc, ta), count in sorted(counts.items())
        ],
        "unequal_mixed_rank_tuples": 0,
    }


def multiply(a, b):
    n = len(a)
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(n))
                       for j in range(n)) for i in range(n))


def rational_rank(matrix):
    rows = [list(map(Fraction, row)) for row in matrix]
    n, rank = len(rows), 0
    for col in range(n):
        pivot = next((i for i in range(rank, n) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        scale = rows[rank][col]
        rows[rank] = [x / scale for x in rows[rank]]
        for i in range(n):
            if i != rank:
                scale = rows[i][col]
                rows[i] = [x - scale * y for x, y in zip(rows[i], rows[rank])]
        rank += 1
    return rank


def diagonal(entries):
    return tuple(tuple(x if i == j else 0 for j in range(len(entries)))
                 for i, x in enumerate(entries))


def surviving_model():
    """Recheck the exact non-strict diagonal model already recorded in C-R20."""
    leading = {
        "F": diagonal((1, 1, 1, 0)),
        "T": diagonal((1, 1, 2, 0)),
        "A": diagonal((1, 1, 0, 1)),
        "B": diagonal((1, 1, 0, 1)),
        "C": diagonal((1, 1, 0, 1)),
    }
    relations = (("FA", "AF"), ("FB", "AT"), ("FC", "BF"),
                 ("TA", "BT"), ("TB", "CF"), ("TC", "CT"))
    prod = lambda word: multiply(*(leading[x] for x in word))
    assert all(prod(left) == prod(right) for left, right in relations)
    ranks = {name: rational_rank(matrix) for name, matrix in leading.items()}
    assert set(ranks.values()) == {3}
    mixed = {word: rational_rank(prod(word))
             for word in ("FF", "TT", "FC", "BF", "TA", "BT", "TB", "CF", "FB", "AT")}
    assert mixed == {"FF": 3, "TT": 3, "FC": 2, "BF": 2, "TA": 2,
                     "BT": 2, "TB": 2, "CF": 2, "FB": 2, "AT": 2}
    homogeneous_diagonals = {
        "f": (1, 1, 1, 0, 1), "t": (1, 1, 2, 0, 1),
        "0": (1, 1, 0, 1, 1), "1": (1, 1, 0, 1, 1),
        "2": (1, 1, 0, 1, 1), "<": (1, 0, 0, 0, 1),
        ">": (1, 0, 0, 0, 1),
    }
    rules = (("f0", "0f"), ("f1", "0t"), ("f2", "1f"),
             ("t0", "1t"), ("t1", "2f"), ("t2", "2t"),
             ("<0", "<t"), ("<1", "<ff"), ("<2", "<ft"),
             ("f>", ">"), ("t>", "2>"))
    def evaluate(word):
        answer = [1] * 5
        for symbol in word:
            answer = [a * b for a, b in zip(answer, homogeneous_diagonals[symbol])]
        return tuple(answer)
    assert all(evaluate(left) == evaluate(right) for left, right in rules)
    return {
        "field": "Q (hence R)",
        "digit_ranks": ranks,
        "product_ranks": mixed,
        "six_radix_equations": True,
        "eleven_rewrite_rule_equalities": True,
        "strict_rules": 0,
        "role": "The refined rank-two residual remains nonempty under weak orientation.",
    }


def main():
    result = {
        "theorem": "C-R21 corank-one mixed-rank equality",
        "grade": "EXECUTED exact calibrations; proof is in C-R21.md",
        "finite_field_censuses": [census(2), census(3)],
        "surviving_weak_model": surviving_model(),
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
