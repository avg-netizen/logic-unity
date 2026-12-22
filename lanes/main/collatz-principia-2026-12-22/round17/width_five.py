#!/usr/bin/env python3
"""Check the width-five certificate and the leading-graph bounds in Windows.md."""
from collections import Counter
from fractions import Fraction
from pathlib import Path
import re
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_rows():
    text = Path(__file__).with_name("FiveData.lean").read_text(encoding="utf-8")
    text = text.split("def rows : List Row :=", 1)[1].split("theorem valid", 1)[0]
    pattern = r"⟨(\d+), (\d+)⟩"
    require(re.sub(pattern, "", text).replace(",", "").split() == ["[", "]"],
            "unexpected data syntax")
    rows = [(int(n), int(v)) for n, v in re.findall(pattern, text)]
    require(len(rows) == len(dict(rows)) == 380, "wrong size or duplicate")
    require(all(n > 0 and v > 0 for n, v in rows), "nonpositive data")
    return rows


def shortcut(n):
    return (3*n + 1)//2 if n % 2 else n//2


def moments(x):
    """Include precisely the genuine centres, numbered from the units end."""
    digits = []
    while x:
        x, remainder = divmod(x, 3)
        digits.append(remainder)
    padded = [-1, -1] + digits + [-2, -2]
    out = Counter()
    for i in range(len(digits)):
        word = tuple(padded[i:i+5])
        out[word, 0] += 1
        out[word, 1] += i
    return out


def difference(n, padding):
    parity = n % 2
    x = (n + parity) * 3**padding - parity
    y = shortcut(x)
    require(x % 2 == parity, "parity not preserved")
    require(y == (shortcut(n) + parity) * 3**padding - parity, "image mismatch")
    diff = moments(y)
    diff.subtract(moments(x))
    return x, diff


def check(rows, padding):
    totals = Counter()
    for n, weight in rows:
        _, diff = difference(n, padding)
        for key, change in diff.items():
            totals[key] += weight * change
    require(all(change == 0 for change in totals.values()), "nonzero window moment")
    return len(totals)//2


def graph_bound(width, maximize=True):
    """Give and check a cycle and a matching integer potential on every arc."""
    require(width >= 3 and width % 2 == 1, "need odd width at least three")
    h = 3**(width-2)
    arcs = {p: ((3*p//2, 3*p//2+1) if p < 2*h else (p//2,))
            for p in range(h, 3*h)}
    # The extreme successor is a search heuristic. The potential verifies optimality.
    seen = {}
    walk = []
    p = h
    while p not in seen:
        seen[p] = len(walk)
        walk.append(p)
        p = arcs[p][0 if maximize else -1]
    cycle = walk[seen[p]:]
    mean = Fraction(sum(p < 2*h for p in cycle), len(cycle))
    direction = 1 if maximize else -1
    excess = {p: direction * (mean.denominator * (p < 2*h) - mean.numerator) for p in arcs}
    # Longest paths with the empty path allowed.
    potential = dict.fromkeys(arcs, 0)
    for _ in arcs:
        updated = {p: max(0, excess[p] + max(potential[q] for q in adj))
                   for p, adj in arcs.items()}
        if updated == potential:
            break
        potential = updated
    require(all(q in arcs[p] for p, q in zip(cycle, cycle[1:] + cycle[:1])), "bad cycle")
    require(all(potential[p] >= excess[p] + potential[q] for p in arcs for q in arcs[p]),
            "candidate cycle not certified")
    return mean, cycle, potential


def main():
    rows = read_rows()
    mass = sum(v for _, v in rows)
    odd = sum(v for n, v in rows if n % 2)
    require(11*odd == 7*mass and 3**7 > 2**11, "wrong parity ratio")
    print("380 positive base rows. Exact weighted odd fraction 7/11.")
    for padding in (4, 5, 16, 57):
        count = check(rows, padding)
        first = min(difference(n, padding)[0] for n, _ in rows)
        print(f"Padding {padding}. All counts and position sums agree on {count} windows. "
              f"Least input {first}.")
    for n, _ in rows:
        _, at_four = difference(n, 4)
        _, at_eleven = difference(n, 11)
        for word, power in set(at_four) | set(at_eleven):
            wanted = at_four[word, power] + (7*at_four[word, 0] if power else 0)
            require(at_eleven[word, power] == wanted, "shift identity failed")
    control = rows.copy()
    n, v = control[0]
    control[0] = n, v+1
    try:
        check(control, 4)
    except ValueError as exc:
        if str(exc) != "nonzero window moment":
            raise
    else:
        raise ValueError("the altered-weight control passed unexpectedly")
    print("Row-wise shift checks passed. The altered-weight control failed as expected.")
    for width in (3, 5, 7, 9):
        lo, _, _ = graph_bound(width, False)
        hi, cycle, _ = graph_bound(width)
        require(3**lo.numerator < 2**lo.denominator, "wrong lower sign")
        require(3**hi.numerator > 2**hi.denominator, "wrong upper sign")
        if width == 5:
            require(hi == Fraction(odd, mass), "upper bound misses certificate")
        print(f"Width {width}. Graph range [{lo}, {hi}]. Upper cycle has {len(cycle)} arcs.")
    if "--rows" in sys.argv[1:]:
        for n, v in rows:
            print(n, v)


if __name__ == "__main__":
    main()
