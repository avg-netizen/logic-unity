"""Full-row controls for the alternating wide I-1 ribbon recurrence.

The explicit recurrence never calls Copied or M to predict a row.
Its output is compared with the independently transcribed literal
operation. This checks finite instances of the hand invariant.
"""
import argparse
from itertools import chain

import blp
from i1_wide_three_row_controls import SEED


def ribbon(w, p, c):
    even = [
        ((0, 1, 2, *w[:i], p, *range(c, c+i+2)), i+3)
        for i in range(len(w)+1)
    ]
    odd = ((0, 1, 2, *w, p, *range(c, c+len(w)+3)), len(w)+3)
    return even + [odd]


def x(p, c, i):
    return ((0, 1, p, c, i, i+1), 3)


def y(p, b, c, i):
    return ((p, b, c, i-1, i, i+1), 2)


def z(p, b, i):
    return ((p, b, i, i+1), 1)


def tail(w, p, b, c, k, is_y):
    """Ribbon, then k complete moving words and optionally X,Y."""
    rows = ribbon(w, p, c)
    d = c + len(rows)
    rows.extend(chain.from_iterable(
        (x(p, c, i), y(p, b, c, i+1), z(p, b, i+2))
        for i in range(d, d+3*k, 3)
    ))
    if is_y:
        i = d+3*k
        rows += [x(p, c, i), y(p, b, c, i+1)]
    return rows


def unzip(rows):
    return tuple(zip(*rows))


def early_state(n, child):
    """Check every row at all 2n steps through the purely alternating phase."""
    assert n >= 1 and blp.length(child) == 4+3*n
    p, b, c, w = 3, 4+3*n, 6+3*n, ()
    k = n-1
    pattern = blp.M(child)
    assert tuple(zip(*pattern))[c-1:] == tuple(tail(w, p, b, c, k, True))
    for h in range(2*n-1):
        length = blp.length(pattern)
        assert blp.case(pattern) == "M"
        older = w[-1] if w else 2
        assert pattern[0][p-1][-3] == older
        if h % 2 == 0:
            assert pattern[0][c-1][-3] == p
            copied_prefix = []
            p_new, b_new, c_new = c, length-1, length
            is_y = False
        else:
            assert pattern[0][b-1][-3] == p
            assert pattern[0][b-1] == x(older, p, b)[0]
            assert c == b+1
            copied_prefix = [x(older, b, length)]
            p_new, b_new, c_new = b, length, length+1
            k -= 1
            is_y = True
        w = (*w, p)
        p, b, c = p_new, b_new, c_new
        result = copied_prefix + tail(w, p, b, c, k, is_y)
        predicted = unzip(list(zip(*blp.delete(pattern))) + result)
        actual = blp.M(pattern)
        assert predicted == actual
        pattern = actual
    assert blp.length(pattern) == 5*n*n+4*n+5
    assert len(w) == 2*n-1
    assert tuple(zip(*pattern))[c-1:] == tuple(ribbon(w, p, c))
    return pattern, (*w, p), c


def compare(n, child):
    return blp.length(early_state(n, child)[0])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-exponent", type=int, default=6)
    args = parser.parse_args()
    for m in range(1, args.max_exponent+1):
        print(m, 2**m, compare(2**m, blp.E(SEED, m)), flush=True)
