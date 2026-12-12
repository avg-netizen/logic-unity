#!/usr/bin/env python3
"""Check exact balances for the nonadjacent singular finite end-pair pads."""
import argparse
import json
from collections import Counter
from pathlib import Path

from check_regular_middle_certificate import ALPHABET, RULES, masks

SCHEMA = "directional-finite-end-pair-pad-v1"
PROFILES = {"r": "012", "t": "12t"}


def layout(word, branch, shape):
    side, profile = branch.split("-")
    k, j, tail_limit = shape
    if not (word.startswith("<") and word.endswith(">")):
        raise ValueError("invalid markers")
    body = word[1:-1]
    if not k + j + 2 <= len(body) <= k + j + 2 + tail_limit:
        raise ValueError("invalid length")
    if side == "qpn":
        left, p = body[:k], body[k]
        right, q = body[k+1:k+1+j], body[k+1+j]
        pad = p + q
    elif side == "npq":
        q, left, p = body[0], body[1:k+1], body[k+1]
        right = body[k+2:k+2+j]
        pad = q + p
    else:
        raise ValueError("invalid order")
    tail = body[k+j+2:]
    if p not in PROFILES[profile] or q not in "ft" or set(left+right+tail)-{"f", "t"}:
        raise ValueError("invalid digit word")
    return left, pad, right, tail


def features(word, branch, shape):
    left, pad, right, tail = layout(word, branch, shape)
    for l in masks(left):
        for r in masks(right):
            # Keep every empty-tail coefficient, even at the anchored cut.
            yield pad, "offset", l, r
            if tail and (not l or not r):
                yield pad, "tail", tail, l, r


def verify(cert):
    if cert.get("schema") != SCHEMA:
        raise ValueError("unsupported schema")
    branch = cert["branch"]
    if branch not in {f"{o}-{p}" for o in ("qpn", "npq") for p in PROFILES}:
        raise ValueError("unsupported branch")
    shape = cert["shape"]
    if shape not in ([2, 3, 4], [3, 2, 4]):
        raise ValueError("unsupported shape")
    tally = Counter()
    steps = spanning = 0
    for src, dst, weight, path in cert["routes"]:
        if type(weight) is not int or weight <= 0:
            raise ValueError("invalid weight")
        if not path or len(path) % 2 or set(path) - set(ALPHABET):
            raise ValueError("invalid path encoding")
        word, used = src, set()
        for a,b in zip(path[::2],path[1::2]):
            rule, pos = ALPHABET.index(a), ALPHABET.index(b)
            if rule >= len(RULES):
                raise ValueError("invalid rule")
            pre, post = RULES[rule]
            if word[pos:pos+len(pre)] != pre:
                raise ValueError("illegal step")
            word = word[:pos] + post + word[pos+len(pre):]
            used.add(rule)
            steps += 1
        if word != dst:
            raise ValueError("invalid endpoint")
        for k in features(src, branch, shape):
            tally[k] += weight
        for k in features(dst, branch, shape):
            tally[k] -= weight
        spanning += len(used) == len(RULES)
    if not spanning or any(tally.values()):
        raise ValueError("nonzero balance or missing all-rule path")
    return dict(branch=branch, routes=len(cert["routes"]), steps=steps,
                feature_keys=len(tally), all_rule_routes=spanning)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("certificate", type=Path)
    a=p.parse_args()
    print(json.dumps(verify(json.loads(a.certificate.read_text())), sort_keys=True))


if __name__ == "__main__":
    main()
