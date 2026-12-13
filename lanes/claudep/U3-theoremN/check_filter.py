"""Sanity checks for pump4_search.py's value filter (not part of the search budget).

 1. Step-rate benchmark: how many T-steps the filter really does per candidate.
 2. Cross-check against the pre-existing blind BFS (orbit_certificates.reach) on a small
    dimension-4-shaped family: every pumped target reached by the BFS must be a value hit,
    and with a complete BFS the two answers must agree exactly.
 3. The filter's necessary condition, tested directly: along every one-step rewrite of
    every string up to length 7 the value is preserved or mapped by T.
"""
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import pump4_search as P  # noqa: E402
from rewriting import value, rules_respect_values  # noqa: E402
from orbit_certificates import reach  # noqa: E402


def on_trajectory(v, target):
    z = v
    while z != 1:
        z = z >> 1 if not z & 1 else (3 * z + 1) >> 1
        if z == target:
            return True
    return False


def main():
    s3 = P.words(3)
    t = time.monotonic()
    steps = cands = 0
    longest = 0
    for x in "ft012":
        ax, bx = P.affine(x)
        for p in s3[:40]:
            a, b = P.affine(p)
            y = [a + b]
            for _ in range(8):
                y.append(ax * y[-1] + bx)
            for q in s3:
                aq, bq = P.affine(q)
                for n in range(3, 9):
                    z = aq * y[n] + bq
                    cands += 1
                    assert z == value("<" + p + x * n + q + ">")
                    k = 0
                    while z != 1:
                        z = z >> 1 if not z & 1 else (3 * z + 1) >> 1
                        k += 1
                    steps += k
                    longest = max(longest, k)
    dt = time.monotonic() - t
    print("1. benchmark: candidates", cands, "T-steps", steps, "average", round(steps / cands, 1),
          "longest", longest, "seconds", round(dt, 2), "steps/s", int(steps / dt))

    # 2. cross-check with the blind BFS, dimension-4 shape, small strings
    s1 = P.words(1)
    checked = agree = bfs_hits = filt_hits = incomplete = 0
    for x in "ft012":
        for p in s1:
            for q in s1:
                if p.endswith(x) or q.startswith(x):
                    continue
                s = "<" + p + x * 3 + q + ">"
                seen, complete = reach(s, 400000)
                incomplete += not complete
                for c in (6, 12):
                    e = "<" + p + x * (3 + c) + q + ">"
                    b = e in seen
                    f = on_trajectory(value(s), value(e))
                    checked += 1
                    bfs_hits += b
                    filt_hits += f
                    assert f or not b, (s, e)      # BFS-reachable implies value hit
                    agree += (b == f)
    print("2. cross-check: pairs", checked, "BFS reaches", bfs_hits, "value hits", filt_hits,
          "agree", agree, "BFS incomplete for", incomplete, "starts")

    # the same cross-check in the dimension-3 shape, where hits exist
    checked = bfs_hits = filt_hits = both = 0
    for x in "ft012":
        for p in s1:
            for q in s1:
                if p.endswith(x) or q.startswith(x):
                    continue
                for n in (2, 3, 4):
                    s = "<" + p + x * n + q + ">"
                    seen, complete = reach(s, 400000)
                    assert complete
                    for c in (2, 4):
                        e = "<" + p + x * (n + c) + q + ">"
                        b = e in seen
                        f = on_trajectory(value(s), value(e))
                        checked += 1
                        bfs_hits += b
                        filt_hits += f
                        both += (b and f)
                        assert f or not b, (s, e)
    print("   dimension-3 shape: pairs", checked, "BFS reaches", bfs_hits, "value hits", filt_hits,
          "both", both)

    print("3. rules preserve value or apply T, all strings up to length 7:", rules_respect_values(7))


if __name__ == "__main__":
    main()
