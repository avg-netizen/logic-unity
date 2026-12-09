"""C-R05.  Triangular (polynomially bounded) interpretations of the Collatz system T.

A natural matrix interpretation of dimension d is a choice, for each of the seven symbols,
of a (d+1) x (d+1) matrix D = [[M, v], [0, 1]] with non-negative integer entries
("homogenized" form: [s](x) = M x + v).  A rule l -> r is weakly decreasing when
D_l >= D_r entrywise, strictly when moreover the top-right entry decreases.

Theorem U (notes/C-R05.md) : if every D is upper triangular with ones on the diagonal, and
every rule of T is weakly decreasing, then the five digit matrices are the identity and no
rule is strict -- in every dimension.  This file checks the theorem with z3 over unbounded
integers in dimensions 2 and 3, checks the wider class "upper triangular with diagonal
entries 0 or 1" in dimension 2 (the class that bounds derivation lengths polynomially),
and records a bounded search over all dimension-2 interpretations.
"""
from __future__ import annotations

import itertools
import json
import sys

import z3

from rewriting import RULES

SYM = "ft012<>"


def _mm(A, B, D):
    return [[sum(A[i][k] * B[k][j] for k in range(D)) for j in range(D)] for i in range(D)]


def _word(w, X, D):
    A = X[w[0]]
    for s in w[1:]:
        A = _mm(A, X[s], D)
    return A


def _solve(X, cons, D, strict, timeout_s, rules=None):
    for idx, (l, r) in enumerate(rules or RULES):
        Al, Ar = _word(l, X, D), _word(r, X, D)
        for i in range(D):
            for j in range(D):
                c = Al[i][j] >= Ar[i][j]
                if isinstance(c, bool):
                    if not c:
                        return "unsat"
                else:
                    cons.append(c)
        if idx == strict:
            cons.append(Al[0][D - 1] >= Ar[0][D - 1] + 1)
    S = z3.Solver()
    S.set("timeout", timeout_s * 1000)
    S.add(cons)
    return str(S.check())


def unitriangular(d, strict, timeout_s=60, rules=None):
    D = d + 1
    X, cons = {}, []
    for s in SYM:
        A = [[0] * D for _ in range(D)]
        for i in range(D):
            A[i][i] = 1
            for j in range(i + 1, D):
                x = z3.Int("x_%s_%d_%d" % (s, i, j))
                cons.append(x >= 0)
                A[i][j] = x
        X[s] = A
    return _solve(X, cons, D, strict, timeout_s, rules)


def triangular01_dim2(strict, timeout_s=30):
    """Dimension 2, D = [[1, a, v1], [0, b, v2], [0, 0, 1]] with b in {0, 1}: all 128
    choices of the diagonal bits, each over unbounded integers."""
    out = set()
    for bits in itertools.product((0, 1), repeat=7):
        X, cons = {}, []
        for s, b in zip(SYM, bits):
            a, v1, v2 = z3.Int("a_" + s), z3.Int("v1_" + s), z3.Int("v2_" + s)
            cons += [a >= 0, v1 >= 0, v2 >= 0]
            X[s] = [[1, a, v1], [0, b, v2], [0, 0, 1]]
        out.add(_solve(X, cons, 3, strict, timeout_s))
    return sorted(out)


def general_dim2_bounded(strict, bound, timeout_s=120):
    """All dimension-2 interpretations with entries at most `bound` and (1,1) entries >= 1."""
    D = 3
    X, cons = {}, []
    for s in SYM:
        A = [[0] * D for _ in range(D)]
        for i in range(2):
            for j in range(3):
                x = z3.Int("x_%s_%d_%d" % (s, i, j))
                cons += [x >= 0, x <= bound]
                A[i][j] = x
        A[2][2] = 1
        cons.append(A[0][0] >= 1)
        X[s] = A
    return _solve(X, cons, D, strict, timeout_s)


def main():
    names = [l + "->" + r for l, r in RULES]
    out = {
        "what": "triangular interpretations of T, z3",
        "strict_rule_order": names,
        "unitriangular_dim2_unbounded": [unitriangular(2, i) for i in range(11)],
        "unitriangular_dim3_unbounded": [unitriangular(3, i) for i in range(11)],
        "triangular_diag01_dim2_unbounded (set of answers over 128 diagonal patterns)":
            [triangular01_dim2(i) for i in range(11)],
        "general_dim2_entries_le_2": [general_dim2_bounded(i, 2) for i in range(11)],
    }
    json.dump(out, sys.stdout, indent=1)
    print()


if __name__ == "__main__":
    main()
