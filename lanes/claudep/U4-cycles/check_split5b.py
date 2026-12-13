"""Dimension 5: which 6x6 matrices defeat BOTH a period-2 and a period-3 certificate?

Paper claim (REPORT.md, 'Single next step'; NOT Lean-checked).  A a 6x6 matrix of naturals,
A[0][0] >= 1, last row e_5.  If A^(n+2) >= A^n fails for some n >= 4 and A^(n+3) >= A^n
fails for some n >= 4, then the support of the middle 4x4 block of A is exactly one
4-cycle (a cyclic permutation of the four middle states) and no middle state lies on a
closed walk of length 2 or 3.

Random sparse matrices, entries 0..2.
"""
import sys
import time

import numpy as np

NMAX = 12


def main():
    t0 = time.monotonic()
    rng = np.random.default_rng(11)
    both = wrong = 0
    total = 0
    for dens in (0.12, 0.18, 0.25, 0.33):
        A = rng.integers(0, 3, size=(600_000, 6, 6), dtype=np.int64)
        A *= rng.random(size=A.shape) < dens
        A[:, 5, :] = 0
        A[:, 5, 5] = 1
        A[:, 0, 0] = np.maximum(A[:, 0, 0], 1)
        N = A.shape[0]
        total += N
        P = [np.broadcast_to(np.eye(6, dtype=np.int64), A.shape).copy()]
        for _ in range(NMAX + 3):
            P.append(P[-1] @ A)
        assert P[-1].max() < 2 ** 62
        ok2 = np.ones(N, dtype=bool)
        ok3 = np.ones(N, dtype=bool)
        for n in range(4, NMAX + 1):
            ok2 &= (P[n + 2] >= P[n]).all(axis=(1, 2))
            ok3 &= (P[n + 3] >= P[n]).all(axis=(1, 2))
        bad = np.nonzero(~ok2 & ~ok3)[0]
        both += bad.size
        for k in bad:
            S = (A[k, 1:5, 1:5] > 0).astype(int)
            perm = (S.sum(axis=0) == 1).all() and (S.sum(axis=1) == 1).all()
            one_cycle = False
            if perm:
                j, seen = 0, []
                for _ in range(4):
                    seen.append(j)
                    j = int(np.argmax(S[j]))
                one_cycle = j == 0 and len(set(seen)) == 4
            closed = any(P[2][k, i, i] > 0 or P[3][k, i, i] > 0 for i in range(1, 5))
            if not one_cycle or closed:
                wrong += 1
        print(f"density {dens}: {N} matrices, both periods fail on {bad.size}", flush=True)
    print(f"total {total} matrices; both periods fail on {both}; of these not of the claimed "
          f"shape: {wrong}; seconds {round(time.monotonic() - t0, 1)}")
    sys.exit(1 if wrong else 0)


if __name__ == "__main__":
    main()
