#!/usr/bin/env python3
"""Replay literal NPNP routes with all offsets retained."""
import argparse
from collections import Counter
import json
from pathlib import Path

from check_regular_middle_certificate import ALPHABET, RULES, masks


LETTERS = {"r": "012", "f": "01f", "t": "12t"}
SHAPE = [2, 1, 3, 1, 4]


def layout(word, branch):
    if not (word.startswith("<") and word.endswith(">")):
        raise ValueError(f"bad markers: {word!r}")
    body = word[1:-1]
    if not 7 <= len(body) <= 11:
        raise ValueError(f"bad length: {word!r}")
    left, p, right, q, tail = body[:2], body[2], body[3:6], body[6], body[7:]
    if p not in LETTERS[branch[0]] or q not in LETTERS[branch[1]] or set(left + right + tail) - {"f", "t"}:
        raise ValueError(f"bad alternating-pad word: {word!r}")
    return left, p + q, right, tail


def features(word, branch):
    left, pad, right, tail = layout(word, branch)
    for l in masks(left):
        for r in masks(right):
            yield pad, "offset", l, r
            if tail and (not l or not r):
                yield pad, "tail", tail, l, r


def verify(data):
    branch = data.get("branch")
    if data.get("schema") != "singleton-alternating-pad-v1" or data.get("layout") != SHAPE or not isinstance(branch, str) or len(branch) != 2 or any(c not in LETTERS for c in branch):
        raise ValueError("unsupported alternating-pad certificate")
    balance = Counter()
    steps = spanning = 0
    for i, (source, target, weight, route) in enumerate(data["routes"]):
        if type(weight) is not int or weight <= 0:
            raise ValueError(f"bad weight at row {i}")
        if not route or len(route) % 2 or set(route) - set(ALPHABET):
            raise ValueError(f"bad route at row {i}")
        word, seen = source, set()
        for code, offset in zip(route[::2], route[1::2]):
            rule, pos = ALPHABET.index(code), ALPHABET.index(offset)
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
        for key in features(source, branch):
            balance[key] += weight
        for key in features(target, branch):
            balance[key] -= weight
        spanning += len(seen) == len(RULES)
    if not spanning or any(balance.values()):
        raise ValueError("missing all-rule route or nonzero weighted feature balance")
    return {"branch": branch, "routes": len(data["routes"]), "steps": steps,
            "feature_keys": len(balance), "all_rule_routes": spanning,
            "largest_weight_digits": max(len(str(r[2])) for r in data["routes"])}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    path = parser.parse_args().certificate
    print(json.dumps(verify(json.loads(path.read_text())), sort_keys=True))
