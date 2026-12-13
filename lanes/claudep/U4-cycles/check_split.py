"""Numerical check of the split-period pumping dichotomy in dimension 4 (5x5 homogenized).

Claim.  A a 5x5 matrix of naturals, A[0][0] >= 1, last row (0,0,0,0,1).  Then
  (B)  A^(n+3) >= A^n entrywise for every n >= 0,   or
  (A)  A^(n+2) >= A^n entrywise for every n >= 3.
Precisely: (B) holds when (A^3)[i][i] >= 1 for the three middle states i = 1, 2, 3, and (A)
holds otherwise.

Checked here: every 0/1 matrix of that shape (2^19), and random matrices with entries
0..3, for n up to NMAX.  Python integers are not needed: entries stay far below 2^63.
"""
import sys
import time

import numpy as np

NMAX = 9


def check(A, label):
    N = A.shape[0]
    P = [np.broadcast_to(np.eye(5, dtype=np.int64), A.shape).copy()]
    for _ in range(NMAX + 3):
        P.append(P[-1] @ A)
    assert P[-1].max() < 2 ** 62
    d3 = np.stack([P[3][:, i, i] for i in (1, 2, 3)], axis=1)
    caseB = (d3 >= 1).all(axis=1)
    okB = np.ones(N, dtype=bool)
    for n in range(0, NMAX + 1):
        okB &= (P[n + 3] >= P[n]).all(axis=(1, 2))
    okA = np.ones(N, dtype=bool)
    for n in range(3, NMAX + 1):
        okA &= (P[n + 2] >= P[n]).all(axis=(1, 2))
    okA2 = np.ones(N, dtype=bool)                    # the same with n >= 2: expected to fail sometimes
    for n in range(2, NMAX + 1):
        okA2 &= (P[n + 2] >= P[n]).all(axis=(1, 2))
    bad = (caseB & ~okB) | (~caseB & ~okA)
    print(f"{label}: {N} matrices, case B {int(caseB.sum())}, case A {int((~caseB).sum())}, "
          f"violations {int(bad.sum())}; neither period alone suffices: "
          f"pump-by-2 fails on {int((~okA).sum())}, pump-by-3 fails on {int((~okB).sum())}; "
          f"case A with n >= 2 instead of 3 fails on {int((~caseB & ~okA2).sum())}")
    return int(bad.sum())


def main():
    t0 = time.monotonic()
    total = 0
    # all 0/1 matrices: 19 free bits (rows 0..3, A[0][0] = 1)
    idx = np.arange(1 << 19, dtype=np.int64)
    bits = ((idx[:, None] >> np.arange(19)) & 1).astype(np.int64)
    A = np.zeros((idx.size, 5, 5), dtype=np.int64)
    A[:, 4, 4] = 1
    A[:, 0, 0] = 1
    pos = [(i, j) for i in range(4) for j in range(5) if (i, j) != (0, 0)]
    for k, (i, j) in enumerate(pos):
        A[:, i, j] = bits[:, k]
    total += check(A, "all 0/1 matrices")
    rng = np.random.default_rng(1)
    for dens in (0.2, 0.35, 0.5):
        A = rng.integers(0, 4, size=(300_000, 5, 5), dtype=np.int64)
        A *= rng.random(size=A.shape) < dens
        A[:, 4, :] = 0
        A[:, 4, 4] = 1
        A[:, 0, 0] = np.maximum(A[:, 0, 0], 1)
        total += check(A, f"random entries 0..3, density {dens}")
    print("total violations", total, "seconds", round(time.monotonic() - t0, 1))
    sys.exit(1 if total else 0)


if __name__ == "__main__":
    main()
