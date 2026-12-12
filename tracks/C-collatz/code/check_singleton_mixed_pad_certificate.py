#!/usr/bin/env python3
"""Replay literal routes and check exact tagged mixed-pad balance."""
import argparse
from collections import Counter
import json
from pathlib import Path

from check_regular_middle_certificate import ALPHABET, RULES, masks


RIGHT = {"f0": "01f", "t0": "12t"}
SHAPE = [2, 2, 3, 4]


def layout(word, branch):
    if not (word.startswith("<") and word.endswith(">")):
        raise ValueError(f"bad markers: {word!r}")
    body = word[1:-1]
    if not 7 <= len(body) <= 11:
        raise ValueError(f"bad length: {word!r}")
    left, pad, right, tail = body[:2], body[2:4], body[4:7], body[7:]
    if pad[0] not in "012" or pad[1] not in RIGHT[branch] or set(left + right + tail) - {"f", "t"}:
        raise ValueError(f"bad mixed-pad word: {word!r}")
    return left, pad, right, tail


def features(word, branch):
    left, pad, right, tail = layout(word, branch)
    for l in masks(left):
        for r in masks(right):
            if not l or len(r) < 2:
                yield pad, "offset", l, r
            if tail and (not l or not r):
                yield pad, "tail", tail, l, r


def verify(data):
    branch = data.get("branch")
    if data.get("schema") != "singleton-mixed-pad-v1" or data.get("layout") != SHAPE or branch not in RIGHT:
        raise ValueError("unsupported mixed-pad certificate")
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
