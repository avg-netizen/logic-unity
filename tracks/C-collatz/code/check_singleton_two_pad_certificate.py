#!/usr/bin/env python3
"""Independent integer check of the two-trit singleton certificate."""
import argparse
from collections import Counter
import json
from pathlib import Path

from check_regular_middle_certificate import ALPHABET, RULES, masks


PADS = ("01", "10", "11", "12", "21")


def layout(word):
    if not (word.startswith("<") and word.endswith(">")):
        raise ValueError(f"bad markers: {word!r}")
    body = word[1:-1]
    left, pad, right, tail = body[:3], body[3:5], body[5:9], body[9:]
    if not (9 <= len(body) <= 12) or pad not in PADS or set(left + right + tail) - {"f", "t"}:
        raise ValueError(f"bad word layout: {word!r}")
    return left, pad, right, tail


def features(word):
    left, pad, right, tail = layout(word)
    for l in masks(left):
        for r in masks(right):
            if not l or len(r) < 2:
                yield (pad, "offset", l, r)
            if tail and (not l or not r):
                yield (pad, "tail", tail, l, r)


def verify(data):
    if (data.get("schema") != "singleton-two-pad-v1" or data.get("layout") != [3, 2, 4, 3]
            or data.get("pads") != list(PADS)):
        raise ValueError("unsupported certificate layout")
    balance = Counter()
    steps = spanning = 0
    for i, (source, target, weight, route) in enumerate(data["routes"]):
        if type(weight) is not int or weight <= 0:
            raise ValueError(f"bad weight at row {i}")
        if not route or len(route) % 2 or set(route) - set(ALPHABET):
            raise ValueError(f"bad route at row {i}")
        word, seen = source, set()
        for code, index in zip(route[::2], route[1::2]):
            rule, pos = ALPHABET.index(code), ALPHABET.index(index)
            if rule >= len(RULES):
                raise ValueError(f"bad rule at row {i}")
            old, new = RULES[rule]
            if word[pos:pos + len(old)] != old:
                raise ValueError(f"illegal move at row {i}")
            word = word[:pos] + new + word[pos + len(old):]
            seen.add(rule)
            steps += 1
        if word != target:
            raise ValueError(f"wrong endpoint at row {i}")
        for key in features(source):
            balance[key] += weight
        for key in features(target):
            balance[key] -= weight
        spanning += len(seen) == len(RULES)
    if not spanning or any(balance.values()):
        raise ValueError("missing all-rule route or nonzero weighted feature balance")
    return {"routes": len(data["routes"]), "steps": steps, "feature_keys": len(balance),
            "all_rule_routes": spanning, "largest_weight_digits": max(len(str(r[2])) for r in data["routes"])}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    path = parser.parse_args().certificate
    print(json.dumps(verify(json.loads(path.read_text())), sort_keys=True))
