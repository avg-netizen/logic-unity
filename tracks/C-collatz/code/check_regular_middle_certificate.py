#!/usr/bin/env python3
"""Read-only verifier for the regular-middle mixed-moment certificate.

Rule indices and offsets in each route are pairs of lowercase base-36
digits. The layout is three binary digits, one trit, two or three
binary digits, then zero through four binary digits. Markers are literal.
"""
import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

RULES = (
    ("f>", ">"), ("t>", "2>"),
    ("f0", "0f"), ("f1", "0t"), ("f2", "1f"),
    ("t0", "1t"), ("t1", "2f"), ("t2", "2t"),
    ("<0", "<t"), ("<1", "<ff"), ("<2", "<ft"),
)
ALPHABET = "0123456789abcdefghijklmnopqrstuvwxyz"


def layout(word, right_count, alphabet):
    if not (word.startswith("<") and word.endswith(">")):
        raise ValueError(f"bad markers: {word!r}")
    body = word[1:-1]
    fixed = 4 + right_count
    if not (fixed <= len(body) <= fixed + 4):
        raise ValueError(f"bad word length: {word!r}")
    left, trit, right, tail = body[:3], body[3], body[4:fixed], body[fixed:]
    if trit not in alphabet or set(left + right + tail) - {"f", "t"}:
        raise ValueError(f"bad mixed layout: {word!r}")
    return left, trit, right, tail


def masks(bits):
    ones = [j for j, bit in enumerate(bits) if bit == "t"]
    for n in range(len(ones) + 1):
        yield from combinations(ones, n)


def features(word, right_count, alphabet, singleton=False):
    left, trit, right, tail = layout(word, right_count, alphabet)
    for l in masks(left):
        for r in masks(right):
            p, q = len(l), len(r)
            if singleton:
                if p < 1 or q < 2:
                    yield ("offset", l, r)
                if tail and (p < 1 or q < 1):
                    yield ("tail", tail, l, r)
                continue
            if (p < 2 or q < 2) and (p < 1 or q < 3):
                yield ("offset", trit, l, r)
            if tail and (p < 2 or q < 1) and (p < 1 or q < 2):
                # Only genuinely mixed anchored coefficients are shared.
                yield ("tail", None if p and q else trit, tail, l, r)


def verify(data):
    singleton = data.get("schema") == "singleton-one-pad-v1"
    if data.get("schema") == "regular-middle-v1" and data.get("layout") == [3, 1, 2, 4]:
        right_count, alphabet = 2, "012"
    elif (data.get("schema") == "single-singular-middle-v1"
          and data.get("layout") == [3, 1, 3, 4]
          and data.get("trits") in ("01", "12")):
        right_count, alphabet = 3, data["trits"]
    elif singleton and data.get("layout") == [3, 1, 3, 4]:
        right_count, alphabet = 3, "1"
    else:
        raise ValueError("unsupported certificate")
    total = Counter()
    steps = 0
    spanning = 0
    for row, (source, target, weight, packed) in enumerate(data["routes"]):
        if type(weight) is not int or weight <= 0:
            raise ValueError(f"bad weight at row {row}")
        if not packed or len(packed) % 2 or set(packed) - set(ALPHABET):
            raise ValueError(f"bad route encoding at row {row}")
        layout(source,right_count,alphabet)
        layout(target,right_count,alphabet)
        word, seen = source, set()
        for j in range(0, len(packed), 2):
            rule = ALPHABET.index(packed[j])
            pos = ALPHABET.index(packed[j + 1])
            if rule >= len(RULES):
                raise ValueError(f"bad rule {rule} at row {row}")
            old, new = RULES[rule]
            if word[pos:pos + len(old)] != old:
                raise ValueError(f"illegal rewrite at row {row}, step {j // 2}")
            word = word[:pos] + new + word[pos + len(old):]
            seen.add(rule)
            steps += 1
        if word != target:
            raise ValueError(f"wrong target at row {row}")
        spanning += len(seen) == len(RULES)
        for key in features(source,right_count,alphabet,singleton):
            total[key] += weight
        for key in features(target,right_count,alphabet,singleton):
            total[key] -= weight
    if not spanning or any(total.values()):
        raise ValueError("missing all-rule route or nonzero weighted feature balance")
    return {"routes": len(data["routes"]), "steps": steps,
            "feature_keys": len(total), "all_rule_routes": spanning}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    print(json.dumps(verify(json.loads(parser.parse_args().certificate.read_text())), sort_keys=True))
