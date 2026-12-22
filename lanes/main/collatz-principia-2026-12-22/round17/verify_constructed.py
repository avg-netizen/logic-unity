#!/usr/bin/env python3
"""Independent compressed digit replay. Uses no flow graphs or linear solver."""
from collections import defaultdict
from fractions import Fraction
from math import comb
from pathlib import Path
import argparse
import json


def check(ok, message):
    if not ok:
        raise ValueError(message)


def doubled(blocks, e):
    """Read 2*X+e from the units end with one carry, without expanding runs."""
    carry = e
    for word, times in blocks:
        check(word and set(word) <= set("012") and type(times) is int and times > 0,
              "malformed trit block")
        state = carry
        out = []
        for c in word:
            carry, d = divmod(2*int(c) + carry, 3)
            out.append(str(d))
        check(times == 1 or carry == state, "carry not periodic on repeated block")
        yield ''.join(out), times
    if carry:
        yield '1', 1
    else:
        check(out[-1] != '0', "leading zero in doubled word")


def record(tables, width, weight, low, padding, data):
    radius = width//2
    # Include both sentinels, only at genuine centres.
    recent = '<'*(width-1)
    index = 0
    digits = [(low*(width-1), 1)]
    if padding > width-1:
        digits.append((low, padding - (width-1)))
    digits.extend(data)
    digits.append(('>'*radius, 1))
    for text, copies in digits:
        before = recent
        check(copies == 1 or index >= radius, "early repetition")
        distance = len(text)
        occurrences = copies * weight
        for char in text:
            window = recent + char
            if index >= radius:
                tables[0][window] += occurrences
                x = index-radius
                if len(tables) > 1:
                    s = copies*x + distance*copies*(copies-1)//2
                    tables[1][window] += weight*s
                if len(tables) > 2:
                    powers = [copies, s]
                    # Independently telescope consecutive (d+1)-st powers.
                    for d in range(2, len(tables)):
                        num = (x+distance*copies)**(d+1) - x**(d+1)
                        num -= sum(comb(d+1, j)*distance**(d+1-j)*powers[j]
                                   for j in range(d))
                        value, rem = divmod(num, (d+1)*distance)
                        check(rem == 0, "inexact power sum")
                        powers.append(value)
                        tables[d][window] += weight*value
            recent = window[1:]
            index += 1
        check(copies == 1 or recent == before, "window history not periodic")
        index += (copies-1)*distance
    return index-radius


def verify(width, rows, expected=None, extra=0, degree=1):
    check(width >= 3 and width % 2 == 1, "bad width")
    check(degree >= 0, "negative degree")
    tables = [defaultdict(int) for _ in range(degree+1)]
    total = odd = size = longest = shortest = 0
    for weight, e, pad, blocks in rows:
        check(type(weight) is int and weight > 0 and e in (0,1), "bad mass or parity")
        check(type(pad) is int and pad >= width-1 and extra >= 0, "bad padding")
        check(blocks and blocks[-1][0][-1] in '12', "leading zero in X")
        low = '2' if e else '0'
        # With n = 2*X+e, its image is X or 3*X+2. Both ends get
        # the same padding. One more low 2 on X handles the odd branch.
        a = record(tables, width, weight, low, pad+extra, doubled(blocks, e))
        b = record(tables, width, -weight, low, pad+extra+e, blocks)
        check(a == b, "different digit lengths")
        total += weight
        odd += e*weight
        size += 1
        longest = max(a,longest)
        shortest = min(a,shortest) if shortest else a
    check(size > 0, "empty list")
    for d, bins in enumerate(tables):
        check(not any(bins.values()), f"unbalanced moment of order {d}")
    ratio = Fraction(odd, total)
    check(expected is None or ratio == expected, "wrong target fraction")
    side = ""
    if ratio.denominator <= 100000:
        sign = 'above' if 3**ratio.numerator > 2**ratio.denominator else 'below'
        side = f" ({sign} log_3 2)"
    print(f"Width {width}. {size} rows. {len(tables[0])} windows, orders 0 to {degree} agree. "
          f"Odd fraction {ratio}{side}. Lengths {shortest} to {longest}.")
    return ratio


def load_rows(path):
    with path.open() as source:
        for line in source:
            hex_weight, e, padding, blocks = json.loads(line)
            yield int(hex_weight, 16), e, padding, blocks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int, nargs="?", default=7)
    parser.add_argument("--degree", type=int, default=1)
    parser.add_argument("--file", type=Path, help="read rows instead of generating them")
    parser.add_argument("--lower", action="store_true", help="generate the lower cycle")
    parser.add_argument("--extra", type=int, default=0, help="extra common padding")
    args = parser.parse_args()
    if args.file:
        rows = load_rows(args.file)
        expected = None
    else:
        from construct import construct
        from width_five import graph_bound
        expected = graph_bound(args.width, not args.lower)[0]
        rows = construct(args.width, not args.lower, args.degree)
    verify(args.width, rows, expected, args.extra, args.degree)


if __name__ == "__main__":
    main()
