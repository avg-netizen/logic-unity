"""Check every available numerical edge, including when sibling edges are unsupported."""
from collections import Counter
from functools import lru_cache
import json
import sys

sys.path.insert(0, 'tracks/A-reflection-algebra/code')
import blp as B
import level4 as L
from scoped_terms import sequences
from valuation import Unsupported, value
import ordinals as o


@lru_cache(maxsize=None)
def evaluate(s):
    try:
        return value(s)
    except Unsupported:
        return None


@lru_cache(maxsize=None)
def inspect(s):
    p = L.to_blp(s)
    case = B.case(p)
    if case == 'zero':
        return (), evaluate(s) == o.ZERO, 0
    if case == 'limit':
        children = tuple(L.from_blp(B.E(p, m)) for m in range(4))
    elif case == 'successor':
        children = (L.from_blp(B.delete(p)),)
    else:
        assert case == 'M'
        children = (L.from_blp(B.M(p)),)
    v = evaluate(s)
    w = [evaluate(child) for child in children]
    known = [a for a in w if a is not None]
    edges = len(known) if v is not None else 0
    if case == 'limit':
        assert all(o.cmp(a,b) < 0 for a,b in zip(known,known[1:])), s
        assert v is None or all(o.cmp(a,v) < 0 for a in known), s
    elif edges:
        expected = o.add(known[0],o.ONE) if case == 'successor' else known[0]
        assert o.cmp(expected,v) == 0, (s,case,o.pretty(expected),o.pretty(v))
    return children, v is not None and len(known) == len(w), edges


def run(bound=8, layers=3):
    roots = [s for s in sequences(bound) if any(r[0] == 'K' for r in s)]
    front = set(roots)
    stats = []
    for _ in range(layers):
        next_front = set()
        counts = Counter()
        for s in front:
            children, complete, edges = inspect(s)
            counts['distinct inputs'] += 1
            counts['fully evaluable'] += complete
            counts['comparable parent-child edges'] += edges
            next_front.update(children)
        stats.append(counts)
        front = next_front

    @lru_cache(maxsize=None)
    def fully_checked(s, depth):
        if not depth:
            return True
        children, complete, _ = inspect(s)
        return complete and all(fully_checked(child,depth-1) for child in children)

    return {'input bound':bound,'m':list(range(4)),'layers':stats,
            'initial K patterns':len(roots),'roots with every edge fully evaluated for three layers':
            sum(fully_checked(s,layers) for s in roots)}


if __name__ == '__main__':
    print(json.dumps(run(),indent=2))
