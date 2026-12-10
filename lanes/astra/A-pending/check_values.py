"""Use raw blp successors only; compare numerical ordinal notations, including above Γ₀."""
import argparse
from collections import Counter
import json
import sys

sys.path.insert(0, 'tracks/A-reflection-algebra/code')
import blp as B
import level4 as L
import level5_terms as U
from scoped_terms import sequences
from valuation import Unsupported, value
import ordinals as o


def check(s, mmax):
    v = value(s)
    p = L.to_blp(s)
    c = B.case(p)
    if c == 'successor':
        return o.cmp(o.add(value(s[:-1]), o.ONE), v) == 0
    if c == 'M':
        return o.cmp(value(L.from_blp(B.M(p))), v) == 0
    assert c == 'limit'
    previous = None
    for m in range(mmax+1):
        w = value(L.from_blp(B.E(p, m)))
        if o.cmp(w, v) >= 0 or (previous is not None and o.cmp(previous, w) >= 0):
            return False
        previous = w
    return True


def run(bound, mmax):
    groups = Counter()
    for s in sequences(bound):
        if not any(r[0] == 'K' for r in s):
            continue
        try:
            tag = 'pass' if check(s, mmax) else 'FAIL'
        except Unsupported:
            tag = 'unsupported'
        if tag == 'FAIL':
            raise AssertionError((s, L.show(L.V4(s)), o.pretty(value(s))))
        old = L.check(s, mmax)
        group = 'U5' if U.term_of(s) is not None else 'outside U5'
        groups[f'{group}, old {old}, new {tag}'] += 1
    Q = L.THETA_OMEGA[:-1] + (('K',3,4,5,6), ('N',6))
    p = L.to_blp(Q)
    return {'bound': bound, 'mmax': mmax, 'counts': groups,
            'Q': {'old': L.show(L.V4(Q)), 'old check': L.check(Q), 'new': o.pretty(value(Q)),
                  'children': [o.pretty(value(L.from_blp(B.E(p,m)))) for m in range(mmax+1)]}}


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--bound', type=int, default=9)
    parser.add_argument('--mmax', type=int, default=2)
    print(json.dumps(run(**vars(parser.parse_args())), indent=2))
