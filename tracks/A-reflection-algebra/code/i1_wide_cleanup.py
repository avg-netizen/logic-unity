"""Check every row of the final ribbon cleanup, independently of raw M."""
import argparse

import blp
from i1_wide_ribbon import early_state, ribbon, unzip
from i1_wide_three_row_controls import SEED


def append_replacing_last(pat, rows):
    return unzip(list(zip(*blp.delete(pat))) + list(rows))


def cleanup_state(m):
    n = 2**m
    pat, parents, c = early_state(n, blp.E(SEED, m))
    i = 2*n-2
    anchor = parents[i+1]
    steps = 2*n
    while True:
        l = blp.length(pat)
        assert blp.case(pat) == "M"
        lo, hi = parents[i:i+2]
        rename = {0: anchor, 1: c, 2: c+1}
        rename.update({p: c+2+j for j, p in enumerate(parents[:i])})

        def lift(x):
            return rename[x] if x < lo else l+x-lo

        copied = [
            (tuple(map(lift, row)), step)
            for row, step in zip(pat[0][lo-1:hi-1], pat[1][lo-1:hi-1])
        ]
        actual = blp.M(pat)
        assert append_replacing_last(pat, copied) == actual
        s = blp.length(actual)
        assert s == l+3*n-i//2+1
        assert actual[0][-1] == (anchor, c, c+i, l, s, s+1)
        assert actual[1][-1] == 3
        steps += 1

        assert blp.case(actual) == "M"
        even_prefix = ribbon(parents[:i-1], l, s)[:i]
        pat = blp.M(actual)
        assert pat == append_replacing_last(actual, even_prefix)
        steps += 1
        if i == 2:
            t = blp.length(pat)
            assert t == s+1
            request = ((l, s, t, t+1), 1)
            next_limit = ((0, 1, 2, s, t, t+1), 3)
            for expect in (request, next_limit):
                assert blp.case(pat) == "M"
                actual = blp.M(pat)
                assert actual == append_replacing_last(pat, [expect])
                pat = actual
                steps += 1
            break
        assert blp.case(pat) == "del"
        pat = blp.delete(pat)
        steps += 1
        anchor, c = l, s
        i -= 4

    assert blp.case(pat) == "limit"
    assert steps == 7*n//2+1
    assert blp.length(pat) == 27*n*n//4+7*n//2+6
    return pat, steps, parents, anchor, c, l, s


def compare_cleanup(m):
    pattern, steps, *_ = cleanup_state(m)
    return 2**m, steps, blp.length(pattern)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-exponent", type=int, default=6)
    args = parser.parse_args()
    for m in range(1, args.max_exponent+1):
        print(m, *compare_cleanup(m), flush=True)
