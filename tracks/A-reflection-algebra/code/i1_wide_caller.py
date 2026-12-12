"""Exact finite controls for the caller retained after wide cleanup."""
import argparse

import blp
from i1_wide_cleanup import cleanup_state
from i1_wide_ribbon import ribbon, tail, x, unzip


def shift(rows, floor, delta):
    return [(tuple(i if i < floor else i + delta for i in r), s) for r, s in rows]


def check(m, depth):
    n = 2**m
    pat, _, parents, u, v, a, j = cleanup_state(m)
    p0, p1, p2 = parents[:3]
    used = [x(p0, p1, p2)] + tail((p0,), p1, p2, p2+1, n-2, True)
    assert used[1:4] == ribbon((p0,), p1, p2+1)
    renames = {0: u, 1: v, 2: v+1, p0: v+2, p1: v+3}

    def relocate(n):
        return renames[n] if n < p2 else a+n-p2

    expected = [(tuple(map(relocate, r)), s) for r, s in used]
    assert list(zip(*pat))[a-1:j-1] == expected
    assert j-a == 3*n
    first = blp.E(pat, 1)
    for t in range(1, depth+1):
        second = blp.E(first, t)
        off = (3*n+1)*(2**t-1)
        start = a+off
        old = list(zip(*second))[:start-1]
        copied = shift(expected, a, off)
        assert list(zip(*second))[start-1:-1] == copied
        assert second[0][-1] == (0, 1, 2, start, j+off, j+off+1)
        third = blp.E(second, 1)
        assert third == unzip(old + copied + shift(copied, start, 3*n))
    return n, j-a


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-exponent", type=int, default=6)
    parser.add_argument("--outer-depth", type=int, default=3)
    args = parser.parse_args()
    for exponent in range(1, args.max_exponent+1):
        print(exponent, *check(exponent, args.outer_depth), flush=True)
