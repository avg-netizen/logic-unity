"""Capped checks. Run with python3 -B from the repository root."""
import sys
from pathlib import Path
from collections import Counter

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "tracks/A-reflection-algebra/code"))
import blp


def run(t, steps=100000, bound=1000000):
    p = (blp.ZERO[0] + ((0, 1, 2, 3, 4), t), (1, 1, 2, 1))
    stats = Counter()
    peak = 4
    for k in range(steps):
        if len(p[0]) > bound or len(p[0]) == 2:
            break
        q = blp.copied(p)
        kind = blp.kind(p) if q else 'del'
        stats[(kind, len(p[0][-1]))] += 1
        if kind == "transient":
            if k < 400:
                assert q == blp.M(p)
            # Only new rows can require completion if the old tape was stable.
            for r in q[0][len(p[0])-1:]:
                if len(r) == 5 and q[0][r[2]-1][-3] > r[1]:
                    print("completion at call", k+1, p[0][-1], r)
                    return
            p = q
        else:
            assert kind in ('del', 'successor')
            p = blp.delete(p)
        peak = max(peak, len(p[0]))
        if k in (399, 2999):
            print(t, k+1, len(p[0]), peak, stats)
    print(t, sum(stats.values()), len(p[0]), peak, stats)


if __name__ == '__main__':
    for last in [(2, 4, 5), (0, 1, 4, 5)]:
        run(last)
