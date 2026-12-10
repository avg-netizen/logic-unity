"""Independent integer and rewrite checks for the degree-five witness."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from math import gcd
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "C-triangular"))
from binary_paths import NAMES, RULES, derive


def word(n):
    return "<" + bin(n)[3:].replace("0", "f").replace("1", "t") + ">"


def first_return(a, k):
    n = a
    for distance in range(1, 10001):
        n = n//2 if n%2 == 0 else (3*n+1)//2
        if n.bit_length() == k+1:
            return n, distance
        if n == 1:
            return None
    raise ValueError(a)


def verify(path):
    obj = json.loads(path.read_text())
    k, d, cert = obj["length"], obj["degree"], obj["certificate"]
    assert d == 5 and k == 13 and len(set(a for a, _, _ in cert)) == len(cert)
    graph = {a: edge for a in range(1 << k, 2 << k) if (edge := first_return(a,k)) is not None}
    assert len(graph) == 6491
    net = Counter()
    routes, covering = [], []
    steps = Counter()
    for i, (a, b, w) in enumerate(cert):
        assert all(type(x) is int for x in (a,b,w))
        assert a.bit_length() == b.bit_length() == k+1 and w > 0
        target, distance = graph[a]
        assert target == b
        net[a] += w
        net[b] -= w
        steps[distance] += 1
        text = word(a)
        route = derive(text, word(b))
        for rule, pos in route:
            lhs, rhs = RULES[NAMES.index(rule)]
            assert 0 <= pos <= len(text)-len(lhs) and text[pos:pos+len(lhs)] == lhs
            text = text[:pos] + rhs + text[pos+len(lhs):]
        assert text == word(b)
        if {rule for rule, _ in route} == set(NAMES):
            covering.append(i)
        routes.append(len(route))
    assert covering and gcd(*(w for _, _, w in cert)) == 1
    count = 0
    for size in range(d+1):
        for bits in combinations(range(k),size):
            m = sum(1 << j for j in bits)
            assert sum(w for a, w in net.items() if a & m == m) == 0, m
            count += 1
    first = min(covering, key=routes.__getitem__)
    print("sha256", sha256(path.read_bytes()).hexdigest())
    print("first returns",len(graph),"edges",len(cert),"masks",count)
    weights = [w for _,_,w in cert]
    print("weight min/max/total", min(weights), max(weights), sum(weights))
    print("rewrite steps", sum(routes), "all-rule edges", len(covering),
          "longest route", max(routes), "max T steps", max(steps))
    print("shortest all-rule witness", cert[first][:2], "T/rewrite steps",
          graph[cert[first][0]][1], routes[first])
    print("T-step histogram", sorted(steps.items()))


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path, nargs="?", default=HERE / "positive_k13_small.json")
    verify(parser.parse_args().certificate)
