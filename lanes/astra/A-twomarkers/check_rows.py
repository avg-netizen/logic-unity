"""Bounded differential checks against Qi's Python row operations.

Run from the repository root. The expected materialized subtrees and repeated
marker blocks are constructed directly from the placement, without taking a term step.
"""
import json
import sys

sys.path.insert(0, 'tracks/A-reflection-algebra/code')
sys.path.insert(0, 'lanes/astra/A-pending')
import blp
import level4
from scoped_terms import Node, rows_of

N = Node('N')
K = Node('K')


def marker(children):
    return Node('T', tuple(children))


def site(roots, items, forest):
    owner = Node('N', items + (Node('C', forest),))
    return level4.to_blp(rows_of(roots + (Node('N', (owner,)),)))


def main():
    counts = {'M': 0, 'E': 0, 'pair_prefix': 0, 'foreign_moves': 0}
    incoming = [(), (N,), (marker(()),), (marker((K,)),), (marker((N, K)),),
                (marker((K, K)),), (marker((K, K)), marker((K, K)))]
    captured = [(), (N,), (N, N), (Node('N', (N,)),),
                (Node('C', (marker((K, K)),)),), (Node('C', (marker((N, K, N)),)),)]
    largest = 0
    for roots in [(), (N,)]:
        for items in captured:
            for forest in incoming:
                for initial in [(), (N,), (K, N), (K, N, K)]:
                    for d in range(1, 6):
                        prefix = initial + (K,) * (d-1)
                        p = site(roots, items, forest + (marker(prefix + (K,)),))
                        q = site(roots, items, forest + (marker(prefix + (Node('N', items),)),))
                        assert blp.is_blp(p) and blp.case(p) == 'M' and blp.M(p) == q
                        counts['M'] += 1
                        if items:
                            continue
                        assert blp.case(q) == 'limit'
                        for m in range(5):
                            child = site(roots, items, forest + (marker(prefix),) * (2**m))
                            assert blp.E(q, m) == child
                            counts['E'] += 1
                            largest = max(largest, blp.length(child))

    example = site((), (), (marker((K, K)), marker((K, K))))
    assert blp.E(blp.M(site((), (), (marker((K, K, K)),))), 1) == example
    for n in range(32):
        y = 5 + 2*n
        first_four = tuple(p[:4] for p in blp.P_BO)
        p = (first_four[0] + tuple(r for i in range(5, y, 2)
                                    for r in [(0, 1, 2, i, i+1), (2, i, i+1, i+2)]),
             first_four[1] + (2, 1)*n)
        paired = (p[0] + ((0, 1, 2, y, y+1), (2, y, y+1, y+2)), p[1] + (2, 1))
        assert blp.case(paired) == 'M'
        q = blp.M(paired)
        assert blp.case(q) == 'M'
        t = blp.M(q)
        cut = tuple(part[:y+4] for part in t)
        assert cut[0][-1] == tuple(range(y, y+6)) and cut[1][-1] == 2
        counts['pair_prefix'] += 1
        for _ in range(5):
            assert blp.case(cut) == 'M'
            cut = blp.M(cut)
            counts['foreign_moves'] += 1
        expected = site((), (), (marker((Node('K', (N,)),)),))
        shifted = tuple(tuple(v if v < 3 else v+y-3 for v in r) for r in expected[0][2:])
        assert cut == (p[0]+shifted, p[1]+expected[1][2:])
    return dict(checks=counts, max_marker_child_rows=largest,
                first_dyadic_child=dict(rows=example[0], steps=example[1]))


if __name__ == '__main__':
    print(json.dumps(main(), indent=2))
