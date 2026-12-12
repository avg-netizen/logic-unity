#!/usr/bin/env python3
"""Independently check an exact balanced route set for the adjacent FT palette."""
import argparse
from collections import Counter
import json
from pathlib import Path
from check_regular_middle_certificate import ALPHABET, RULES, masks

SCHEMA = "finite-pair-binary-palette-v1"
PROFILES = {"r": "012", "f": "01f", "t": "12t"}


def alphabets(branch):
    side, label = branch.split("-")
    profile, trit = PROFILES[label[0]], label[1]
    active = "012ft" if trit == "x" else trit+"ft"
    return (profile, active) if side == "qpn" else (active, profile)


def layout(word, branch, shape):
    k, j, h = shape
    if word[:1] != "<" or word[-1:] != ">" or not k+j+4 <= len(word) <= k+j+h+4:
        raise ValueError("invalid word boundaries")
    body = word[1:-1]
    left, pad, right, tail = body[:k], body[k:k+2], body[k+2:k+j+2], body[k+j+2:]
    if any(c not in a for c,a in zip(pad, alphabets(branch))) or set(left+right+tail)-set("ft"):
        raise ValueError("invalid palette word")
    return left, pad, right, tail


def features(word, branch, shape):
    left, pad, right, tail = layout(word, branch, shape)
    qpn = branch.startswith("qpn-")
    a,b = (1,2) if qpn else (2,1)
    def merged(p):
        i = int(qpn)
        mapped = "f" if p[i] == "t" else ("0" if branch.endswith("x") and p[i] in "012" else p[i])
        return p[:i]+mapped+p[i+1:]
    for l in masks(left):
        for r in masks(right):
            p,q = len(l),len(r)
            if p<a or q<b+1:
                yield merged(pad) if p and q>=2 else pad, "offset", l, r
            if tail and (p<a or q<b):
                yield merged(pad) if p and q else pad, "tail", tail, l, r


def verify(data):
    if data.get("schema") != SCHEMA:
        raise ValueError("unsupported schema")
    branch = data["branch"]
    if branch not in {f"{s}-{p}{a}" for s in ("qpn","npq") for p in PROFILES for a in "012x"}:
        raise ValueError("unsupported branch")
    shape = data["shape"]
    if shape not in ([2,3,4],[3,2,4]):
        raise ValueError("unsupported shape")
    total = Counter()
    steps = spanning = 0
    for src,dst,w,path in data["routes"]:
        if type(w) is not int or w<=0 or not path or len(path)%2 or set(path)-set(ALPHABET):
            raise ValueError("invalid route encoding")
        state, used = src,set()
        for a,b in zip(path[::2],path[1::2]):
            i,j = ALPHABET.index(a),ALPHABET.index(b)
            if i>=len(RULES):
                raise ValueError("invalid rule")
            lhs,rhs=RULES[i]
            if state[j:j+len(lhs)]!=lhs:
                raise ValueError("illegal route step")
            state=state[:j]+rhs+state[j+len(lhs):]
            used.add(i)
            steps+=1
        if state!=dst:
            raise ValueError("invalid route endpoint")
        for key in features(src,branch,shape):
            total[key]+=w
        for key in features(dst,branch,shape):
            total[key]-=w
        spanning+=len(used)==len(RULES)
    if not spanning or any(total.values()):
        raise ValueError("nonzero balance or no all-rule route")
    return dict(branch=branch,routes=len(data["routes"]),steps=steps,
                feature_keys=len(total),all_rule_routes=spanning)


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate",type=Path)
    args=parser.parse_args()
    print(json.dumps(verify(json.loads(args.certificate.read_text())),sort_keys=True))
