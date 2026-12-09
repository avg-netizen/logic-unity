"""Laver tables A_n and term evaluation.

A_n is the unique binary operation * on {1, ..., 2^n} with
    a * 1 = a + 1 (mod 2^n, representatives 1..2^n)   and
    a * (b * c) = (a * b) * (a * c)                   (left self-distributivity, LD).
It is computed by the double recursion  a * b = (a * (b-1)) * (a+1),  rows from a = 2^n
downwards, because a * (b-1) > a for a < 2^n.

Everything here is finite and unconditional.  Nothing in this file uses or checks any
large-cardinal statement.

Terms over one generator x are nested tuples:  "x"  or  (left, right).
"""
from __future__ import annotations

import json
import sys
from functools import lru_cache


@lru_cache(maxsize=None)
def table(n: int):
    """Return T with T[a][b] = a * b in A_n, indices 1..2^n (index 0 unused)."""
    N = 1 << n
    T = [None] * (N + 1)
    T[N] = list(range(N + 1))  # 2^n * b = b
    for a in range(N - 1, 0, -1):
        row = [0] * (N + 1)
        row[1] = a + 1
        up = a + 1
        for b in range(2, N + 1):
            row[b] = T[row[b - 1]][up]
        T[a] = row
    return T


def is_left_distributive(n: int) -> bool:
    T = table(n)
    N = 1 << n
    for a in range(1, N + 1):
        Ta = T[a]
        for b in range(1, N + 1):
            Tab = T[Ta[b]]
            Tb = T[b]
            for c in range(1, N + 1):
                if Ta[Tb[c]] != Tab[Ta[c]]:
                    return False
    return True


def period(n: int, a: int) -> int:
    """Least p (a power of 2) with a*(b+p) = a*b for all b: the period of row a."""
    T = table(n)
    N = 1 << n
    row = T[a]
    p = 1
    while p < N:
        if all(row[b] == row[b + p] for b in range(1, N - p + 1)):
            return p
        p *= 2
    return N


def projection_is_hom(n: int) -> bool:
    """a -> a mod 2^(n-1) (0 read as 2^(n-1)) is a homomorphism A_n -> A_(n-1)."""
    if n == 0:
        return True
    T, S = table(n), table(n - 1)
    N, M = 1 << n, 1 << (n - 1)
    red = lambda a: ((a - 1) % M) + 1
    return all(red(T[a][b]) == S[red(a)][red(b)] for a in range(1, N + 1) for b in range(1, N + 1))


def evaluate(term, n: int) -> int:
    """Value of a one-generator term in A_n with x = 1."""
    T = table(n)

    def ev(t):
        if t == "x":
            return 1
        return T[ev(t[0])][ev(t[1])]

    return ev(term)


def terms(size: int):
    """All one-generator terms with exactly `size` leaves."""
    return _terms(size)


@lru_cache(maxsize=None)
def _terms(size: int):
    if size == 1:
        return ("x",)
    out = []
    for k in range(1, size):
        for l in _terms(k):
            for r in _terms(size - k):
                out.append((l, r))
    return tuple(out)


def show(term) -> str:
    return "x" if term == "x" else "(" + show(term[0]) + "*" + show(term[1]) + ")"


def main(max_n: int = 11, ld_n: int = 6):
    out = {
        "what": "Laver tables A_n: periods of row 1, LD and projection checks",
        "period_of_row_1": {n: period(n, 1) for n in range(0, max_n + 1)},
        "LD_checked_exhaustively_for_n_le": ld_n,
        "LD_ok": all(is_left_distributive(n) for n in range(0, ld_n + 1)),
        "projection_hom_ok_for_n_le": min(max_n, 9),
        "projection_ok": all(projection_is_hom(n) for n in range(1, min(max_n, 9) + 1)),
        "row_periods_A4": [period(4, a) for a in range(1, 17)],
    }
    json.dump(out, sys.stdout, indent=1)
    print()


if __name__ == "__main__":
    main()
