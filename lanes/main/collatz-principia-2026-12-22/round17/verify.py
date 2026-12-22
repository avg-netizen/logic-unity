#!/usr/bin/env python3
"""Replay the Lean data with exact Python integers and no solver dependencies."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent


def require(ok, what):
    if not ok:
        raise ValueError(what)


def edges(module):
    """Read only the explicit tuple literals between the data and the proofs."""
    source = (HERE / (module + ".lean")).read_text(encoding="utf-8")
    data = source.split("def edges : List Edge :=", 1)[1].split("theorem paths", 1)[0]
    pattern = r"⟨\[([012,]+)\], \[([012,]+)\], (\d+), (\d+)⟩"
    items = re.findall(pattern, data)
    require(re.sub(pattern, "", data).strip().replace(",", "").split() == ["[", "]"],
            "unexpected syntax in edge data")
    for x, y, t, v in items:
        yield x.replace(",", ""), y.replace(",", ""), int(t), int(v)


def number(w):
    return int("1" + w, 3)


def scan(carry, word):
    result = []
    for digit in word:
        q, carry = divmod(3 * carry + int(digit), 2)
        result.append(str(q))
    return "".join(result) + ("2" if carry else "")


def step(w):
    if not w:
        return ""
    first, tail = w[0], w[1:]
    if first == "0":
        return scan(1, tail)
    if first == "1":
        return scan(0, scan(0, tail))
    return scan(0, scan(1, tail))


def views(w, mode):
    trits = tuple(map(int, w))
    if mode == "carry":
        return trits + tuple(number(w[:j]) % 4 for j in range(1, len(w) + 1))
    require(number(w).bit_length() == 15, "different binary length")
    return trits + tuple((number(w) >> i) & 1 for i in range(14))


def verify(module, k, size, mode):
    data = list(edges(module))
    require(len(data) == size and len({a for a, _, _, _ in data}) == size,
            "wrong size or repeated source")
    signed = Counter()
    total = r_steps = t_steps = 0
    minimum = 3 ** (k+1)
    for a, b, t, v in data:
        require(t > 0 and v > 0 and len(a) == k == len(b), (a, b, t, v))
        total += v
        w = a
        for j in range(t):
            require(w and (j == 0 or len(w) != k), ("not first return", a, j))
            n = number(w)
            for _ in range(1 if w[0] == "0" else 2):
                minimum = min(minimum, n)
                n = n // 2 if n % 2 == 0 else (3*n + 1) // 2
                t_steps += 1
            w = step(w)
            r_steps += 1
            require(n == number(w), ("arithmetic mismatch", a, w))
        require(w == b, ("wrong return", a, b, t))
        signed[views(a, mode)] += v
        signed[views(b, mode)] -= v
    width = len(next(iter(signed)))
    tests = list(combinations(range(width), 2))
    if mode == "carry":
        tests += list(combinations(range(k), 3))
    for indices in tests:
        histogram = Counter()
        for values, delta in signed.items():
            histogram[tuple(values[i] for i in indices)] += delta
        require(all(v == 0 for v in histogram.values()), ("unbalanced", indices))
    print(f"{module} passed. {size} paths, {r_steps} R steps, {t_steps} shortcut steps, "
          f"{len(tests)} projections. Least shortcut input {minimum}. "
          f"Total multiplicity {total}.")


if __name__ == "__main__":
    verify("Combined", 8, 757, "carry")
    verify("Mixed", 9, 411, "binary")
