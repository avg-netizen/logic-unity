"""Exact bounded controls for the wide three-row I-1 candidate.

Checks conjectured move counts and lengths against raw operations.
This is not an all-branch recurrence or a rank proof.
"""
import argparse

import blp


SEED = blp.blp(
    (0, 1, 2), 1,
    (0, 1, 2, 3), 1,
    (0, 1, 2, 3, 4), 2,
    (0, 1, 2, 4, 5), 2,
    (0, 1, 2, 4, 5, 6), 3,
    (2, 3, 4, 5, 6, 7), 2,
    (2, 3, 7, 8), 1,
    (0, 1, 2, 5, 8, 9), 3,
)


def audit(m):
    n = 2**m
    pattern = blp.E(SEED, m)
    moves = 0
    early = None
    bound = 7*n//2 + 1
    while (kind := blp.case(pattern)) in {"M", "del"}:
        assert moves < bound
        old_size = blp.length(pattern)
        pattern = blp.M(pattern) if kind == "M" else blp.delete(pattern)
        assert blp.is_blp(pattern)
        if moves < 2*n:
            if moves == 0:
                advance = 3*n + 2
            elif moves % 2 == 1:
                advance = 3*n - 1 - (moves - 1)//2
            else:
                advance = 3*n - (moves - 2)//2
            assert kind == "M" and blp.length(pattern) - old_size == advance
        moves += 1
        if moves == 2*n:
            early = blp.length(pattern)
            assert early == 5*n*n + 4*n + 5
    assert kind == "limit"
    assert moves == bound
    end = blp.length(pattern)
    assert end == 27*n*n//4 + 7*n//2 + 6
    assert pattern[0][-1] == (0, 1, 2, end - 1, end, end + 1)
    return n, early, moves, end


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-exponent", type=int, default=6)
    args = parser.parse_args()
    for exponent in range(1, args.max_exponent + 1):
        print(exponent, *audit(exponent), flush=True)
