#!/usr/bin/env python3
"""Verify literal tagged pads with a zero-binary or zero-trit matching neighbor."""
import argparse
from collections import Counter
import json
from pathlib import Path

from check_regular_middle_certificate import ALPHABET, RULES, masks


LETTERS = {"r": "012", "f": "01f", "t": "12t"}
WIDTHS = {"npnn": (2, 3), "nnpn": (3, 2)}
SCHEMAS = {"singleton-zero-neighbor-pad-v1", "singleton-zero-trit-neighbor-pad-v1"}
PAIR_SCHEMA = "persistent-end-pair-pad-v1"


def alphabets(branch, zero_trit=False, pair=False):
    side, profile = branch.split("-")
    if pair:
        q, p = (LETTERS[x] for x in profile)
        return (p, q) if side == "qpn" else (q, p)
    neighbor = "012" if zero_trit else "ft"
    return (LETTERS[profile], neighbor) if side == "npnn" else (neighbor, LETTERS[profile])


def layout(word, branch, zero_trit=False, shape=None, pair=False):
    if not (word.startswith("<") and word.endswith(">")):
        raise ValueError(f"bad markers: {word!r}")
    body = word[1:-1]
    k, j = shape if shape is not None else WIDTHS[branch.split("-")[0]]
    if not (k+2+j) <= len(body) <= (k+2+j+4):
        raise ValueError(f"bad length: {word!r}")
    left, pad, right, tail = body[:k], body[k:k+2], body[k+2:k+2+j], body[k+2+j:]
    a, b = alphabets(branch, zero_trit, pair)
    if pad[0] not in a or pad[1] not in b or set(left + right + tail) - {"f", "t"}:
        raise ValueError(f"bad zero-neighbor pad: {word!r}")
    return left, pad, right, tail


def features(word, branch, zero_trit=False, shape=None, pair=False):
    left, pad, right, tail = layout(word, branch, zero_trit, shape, pair)
    for l in masks(left):
        for r in masks(right):
            if not l or len(r) < 2:
                yield pad, "offset", l, r
            if tail and (not l or not r):
                yield pad, "tail", tail, l, r


def verify(data):
    branch = data.get("branch")
    schema = data.get("schema")
    if not isinstance(schema, str) or schema not in SCHEMAS | {PAIR_SCHEMA}:
        raise ValueError("unsupported certificate layout")
    pair = schema == PAIR_SCHEMA
    if pair:
        branches = {f"{s}-{q}{p}" for s in ("qpn", "npq") for q in LETTERS for p in LETTERS}
    else:
        branches = {f"{p}-{q}" for p in WIDTHS for q in LETTERS}
    if not isinstance(branch, str) or branch not in branches:
        raise ValueError("unsupported branch")
    zero_trit = schema == "singleton-zero-trit-neighbor-pad-v1"
    chart = data.get("layout")
    if pair:
        if chart not in ([2, 2, 3, 4], [3, 2, 2, 4]):
            raise ValueError("unsupported certificate layout")
        k, j = chart[0], chart[2]
    else:
        k, j = WIDTHS[branch.split("-")[0]]
    if zero_trit and branch == "nnpn-r" and chart == [2, 2, 3, 4]:
        k, j = 2, 3
    if chart != [k, 2, j, 4]:
        raise ValueError("unsupported certificate layout")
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
        for key in features(source, branch, zero_trit, (k, j), pair):
            balance[key] += weight
        for key in features(target, branch, zero_trit, (k, j), pair):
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
