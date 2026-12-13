"""Numerical check of the split-period dichotomy proposed for dimension 5 (6x6 homogenized).

Claim (paper argument in REPORT.md, 'Single next step'; NOT Lean-checked).  A a 6x6 matrix
of naturals, A[0][0] >= 1, last row e_5.  Then
    A^(n+4) >= A^n entrywise for every n >= 4,   or
    A^(n+3) >= A^n entrywise for every n >= 1.
Random matrices only (the zero-one family has 2^29 members).
"""
import sys
import time

import numpy as np

NMAX = 11


def check(A, label):
    N = A.shape[0]
    P = [np.broadcast_to(np.eye(6, dtype=np.int64), A.shape).copy()]
    for _ in range(NMAX + 4):
        P.append(P[-1] @ A)
    assert P[-1].max() < 2 ** 62
    ok4 = np.ones(N, dtype=bool)
    for n in range(4, NMAX + 1):
        ok4 &= (P[n + 4] >= P[n]).all(axis=(1, 2))
    ok3 = np.ones(N, dtype=bool)
    for n in range(1, NMAX + 1):
        ok3 &= (P[n + 3] >= P[n]).all(axis=(1, 2))
    ok2 = np.ones(N, dtype=bool)
    for n in range(4, NMAX + 1):
        ok2 &= (P[n + 2] >= P[n]).all(axis=(1, 2))
    bad = ~ok4 & ~ok3
    print(f"{label}: {N} matrices; pump-by-4 (n>=4) fails on {int((~ok4).sum())}, "
          f"pump-by-3 (n>=1) fails on {int((~ok3).sum())}, both fail on {int(bad.sum())}; "
          f"for comparison pump-by-2 or pump-by-3 both fail on {int((~ok2 & ~ok3).sum())}")
    return int(bad.sum())


def main():
    t0 = time.monotonic()
    rng = np.random.default_rng(5)
    total = 0
    for hi, dens in ((2, 0.15), (2, 0.25), (2, 0.4), (3, 0.2), (3, 0.3)):
        A = rng.integers(0, hi + 1, size=(400_000, 6, 6), dtype=np.int64)
        A *= rng.random(size=A.shape) < dens
        A[:, 5, :] = 0
        A[:, 5, 5] = 1
        A[:, 0, 0] = np.maximum(A[:, 0, 0], 1)
        total += check(A, f"entries 0..{hi}, density {dens}")
    print("total violations", total, "seconds", round(time.monotonic() - t0, 1))
    sys.exit(1 if total else 0)


if __name__ == "__main__":
    main()
