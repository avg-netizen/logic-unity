"""Exact finite marked-degree test from C-R24; standard library only.

Run without arguments for the five controls. With --input FILE, read full
homogeneous matrices under keys f,t,L,R (integers or rational strings).
"""

from __future__ import annotations

import argparse
from collections import deque
from fractions import Fraction as Q
import json
from pathlib import Path


def matrix(rows):
    out = tuple(tuple(Q(x) for x in row) for row in rows)
    assert out and all(len(row) == len(out) for row in out)
    return out


def identity(n):
    return matrix([[int(i == j) for j in range(n)] for i in range(n)])


def mul(a, b):
    n = len(a)
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(n))
                       for j in range(n)) for i in range(n))


def mv(a, v):
    return tuple(sum(x * y for x, y in zip(row, v)) for row in a)


def row_mul(v, a):
    return tuple(sum(v[i] * a[i][j] for i in range(len(a)))
                 for j in range(len(a)))


def sub(a, b):
    return tuple(tuple(x - y for x, y in zip(ar, br))
                 for ar, br in zip(a, b))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


class Basis:
    """Keep actual columns and witnesses; use echelon columns for membership."""

    def __init__(self, n):
        self.n = n
        self.items = []
        self.echelon = []

    def residual(self, v):
        v = list(v)
        for pivot, b in self.echelon:
            if v[pivot]:
                c = v[pivot]
                v = [x - c * y for x, y in zip(v, b)]
        return v

    def contains(self, v):
        return not any(self.residual(v))

    def add(self, v, word):
        r = self.residual(v)
        pivot = next((i for i, x in enumerate(r) if x), None)
        if pivot is None:
            return False
        c = r[pivot]
        self.echelon.append((pivot, tuple(x / c for x in r)))
        self.echelon.sort(key=lambda e: e[0])
        self.items.append((tuple(v), word))
        return True

    def __len__(self):
        return len(self.items)


def reachable(f, e, rho):
    b = Basis(len(f))
    pending = deque()
    if b.add(rho, ""):
        pending.append((rho, ""))
    while pending:
        v, word = pending.popleft()
        for symbol, a in (("F", f), ("E", e)):
            av, aw = mv(a, v), symbol + word
            if b.add(av, aw):
                pending.append((av, aw))
    return b


def next_space(f, e, old):
    n = len(f)
    new = Basis(n)
    for v, word in old.items:
        v, word = mv(e, v), "E" + word
        for _ in range(n):
            new.add(v, word)
            v, word = mv(f, v), "F" + word
    assert all(old.contains(v) for v, _ in new.items)
    assert all(new.contains(mv(a, v))
               for v, _ in new.items for a in (f, e))
    return new


def degree_profile(f, t, left, right):
    n = len(f)
    assert all(len(a) == n for a in (t, left, right))
    bottom = tuple(Q(int(j == n - 1)) for j in range(n))
    assert all(a[-1] == bottom for a in (f, t, left, right))
    e = sub(t, f)
    lam = left[0]
    rho = tuple(right[i][-1] for i in range(n))
    spaces = [reachable(f, e, rho)]
    for _ in range(n + 1):
        new = next_space(f, e, spaces[-1])
        same = len(new) == len(spaces[-1])
        spaces.append(new)
        if same:
            break
    assert len(spaces[-1]) == len(spaces[-2])
    visible = [any(dot(lam, v) for v, _ in b.items) for b in spaces]
    finite = not visible[-1]
    degree = next((k - 1 for k in range(1, len(spaces)) if not visible[k]), None)
    assert finite == (degree is not None)
    if finite:
        assert degree <= n - 1
    witness = next(((word, dot(lam, v)) for v, word in spaces[-1].items
                    if dot(lam, v)), None)
    return {
        "homogeneous_states": n,
        "affine_dimension": n - 1,
        "space_dimensions": [len(b) for b in spaces],
        "visible_layers": visible,
        "least_degree": degree if finite else "infinite",
        "persistent_dimension": len(spaces[-1]),
        "persistent_visible": not finite,
        "persistent_coefficient_witness": None if witness is None else {
            "mask": witness[0], "coefficient": str(witness[1])},
    }


def homogeneous(leading, column=None):
    d = len(leading)
    column = [0] * d if column is None else column
    return matrix([list(row) + [column[i]] for i, row in enumerate(leading)]
                  + [[0] * d + [1]])


def rank(a):
    b = Basis(len(a))
    for j in range(len(a)):
        b.add(tuple(a[i][j] for i in range(len(a))), "")
    return len(b)


def weak_control():
    f = matrix([[1, 0, 0, 0], [0, 1, 0, 0],
                [0, 0, 1, 0], [0, 0, 0, 0]])
    t = matrix([[1, 0, 0, 0], [0, "3/4", "1/4", 0],
                [0, "1/4", "3/4", 0], [0, 0, 0, 0]])
    a = matrix([[1, 0, 0, 0], [0, 1, 1, 0],
                [0, 1, 1, 0], [0, 0, 0, 1]])
    l = matrix([[1, 1, 2, 0], [0, 0, 0, 0],
                [0, 0, 0, 0], [0, 0, 0, 0]])
    r = matrix([[1, 0, 0, 0], [0, 0, 0, 0],
                [0, 0, 0, 0], [0, 0, 0, 0]])
    leading = {"f": f, "t": t, "0": a, "1": a, "2": a, "L": l, "R": r}
    interp = {s: homogeneous(m) for s, m in leading.items()}
    rules = [("fR", "R"), ("tR", "2R"), ("f0", "0f"),
             ("f1", "0t"), ("f2", "1f"), ("t0", "1t"),
             ("t1", "2f"), ("t2", "2t"), ("L0", "Lt"),
             ("L1", "Lff"), ("L2", "Lft")]

    def evaluate(word):
        result = identity(5)
        for s in word:
            result = mul(result, interp[s])
        return result

    gaps = [sub(evaluate(u), evaluate(v)) for u, v in rules]
    assert all(x >= 0 for gap in gaps for row in gap for x in row)
    assert all(m[0][0] >= 1 for m in interp.values())
    assert all(x >= 0 for m in interp.values() for row in m for x in row)
    assert all(gap[0][-1] == 0 for gap in gaps)
    assert all(all(x == 0 for row in gap for x in row) for gap in gaps[2:8])
    ranks = {s: rank(leading[s]) for s in "ft012"}
    assert set(ranks.values()) == {3}
    products = {"FF": rank(mul(f, f)), "FC": rank(mul(f, a)),
                "TA": rank(mul(t, a)), "TB": rank(mul(t, a)),
                "FB": rank(mul(f, a))}
    assert products == {"FF": 3, "FC": 2, "TA": 2, "TB": 2, "FB": 2}
    left_difference = row_mul(l[0], sub(t, f))
    assert left_difference == (Q(0), Q(1, 4), Q(-1, 4), Q(0))
    p = degree_profile(interp["f"], interp["t"], interp["L"], interp["R"])
    assert p["least_degree"] == 0
    return {
        "all_eleven_weak_orientations": True,
        "all_first_entries_at_least_one": True,
        "six_digit_equations_exact": True,
        "strict_rules": 0,
        "digit_ranks": ranks,
        "product_ranks": products,
        "left_difference_row": list(map(str, left_difference)),
        "marked_degree_profile": p,
    }


def controls():
    i = identity(5)
    affine = [list(row) for row in i]
    affine[0][-1] = Q(1)
    p1 = degree_profile(i, matrix(affine), i, i)
    assert p1["least_degree"] == 1
    jordan = [list(row) for row in i]
    for j in range(4):
        jordan[j][j + 1] = Q(1)
    p4 = degree_profile(i, matrix(jordan), i, i)
    assert p4["least_degree"] == 4
    i2 = identity(2)
    pi = degree_profile(i2, matrix([[2, 0], [0, 1]]),
                        i2, matrix([[1, 1], [0, 1]]))
    assert pi["least_degree"] == "infinite"
    i3 = identity(3)
    ph = degree_profile(i3, matrix([[1, 0, 1], [0, 2, 0], [0, 0, 1]]),
                        i3, matrix([[1, 0, 0], [0, 1, 1], [0, 0, 1]]))
    assert ph["least_degree"] == 1 and ph["persistent_dimension"] == 1
    assert not ph["persistent_visible"]
    return {
        "grade": "EXECUTED exact rational controls; universal proof in C-R24.md",
        "affine_column_degree_one": p1,
        "sharp_degree_four": p4,
        "visible_infinite_degree": pi,
        "reachable_unobservable_persistent_mode": ph,
        "non_diagonal_weak_hidden_mode": weak_control(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path)
    args = parser.parse_args()
    if args.input:
        data = json.loads(args.input.read_text())
        result = degree_profile(*(matrix(data[k]) for k in ("f", "t", "L", "R")))
    else:
        result = controls()
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
