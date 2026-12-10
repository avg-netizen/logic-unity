"""Transient descent, the old false positives, and controls for the ordinal calculator."""
from collections import Counter
import json
import sys

sys.path.insert(0, 'tracks/A-reflection-algebra/code')
import blp as B
import level4 as L
from scoped_terms import rows_of, sequences, step, term_of
from valuation import Unsupported, value
import ordinals as o


def transient_count(s):
    # Indexed by raw row number. Immediately before unit c the owner ends at c-1.
    counts = [0, 0, 0]
    for row in s:
        if row[0] == 'N':
            counts.append(0)
        else:
            c = len(counts) if row[0] == 'C' else row[3]
            counts.append(1+counts[c-1])
    return counts[-1]


def chains(bound):
    histogram = Counter()
    for s in sequences(bound):
        if not any(r[0] == 'K' for r in s):
            continue
        t, p = term_of(s), L.to_blp(s)
        d = transient_count(s)
        histogram[d] += 1
        for remaining in range(d,0,-1):
            assert B.case(p) == 'M'
            tag, t = step(t)
            s1 = rows_of(t)
            p = B.M(p)
            assert tag == 'M' and L.to_blp(s1) == p and transient_count(s1) == remaining-1
        assert B.case(p) in ('limit','successor')
    return histogram


def old_witnesses():
    K = ('K',3,4,5,6)
    prefix = L.THETA_OMEGA[:-1] + (K,)
    out = {}
    for key, last in [('sibling',('N',6)),('double',K),('child',('N',7))]:
        s = prefix+(last,)
        p = L.to_blp(s)
        tag = B.case(p)
        images = [B.M(p)] if tag == 'M' else [B.E(p,m) for m in range(3)]
        out[key] = {'old value': L.show(L.V4(s)), 'old check': L.check(s),
                    'case': tag, 'children': [{'old value': L.show(L.V4(L.from_blp(q))),
                                              'old check': L.check(L.from_blp(q))}
                                             for q in images]}
    return out


def to_relative(x):
    return tuple((0,to_relative(a),to_relative(b)) for a,b in x)


def controls(bound):
    counts = Counter()
    for s in sequences(bound):
        if any(r[0] == 'K' for r in s):
            continue
        old = to_relative(L.V4(s))
        try:
            current = value(s)
        except Unsupported:
            counts['outside implementation fragment'] += 1
            continue
        assert current == old and o.cmp(current,old) == 0, s
        counts['identical normal forms'] += 1
    return counts


def named():
    # Raw rows, steps and truncation checked independently of any ordinal formula.
    s = (('N',0),('N',3),('N',4),('C',3,4),('T',3,4,6),('N',7),('N',8),('N',8),
         ('C',7,8),('T',7,8,11))
    records = {}
    for tag,k in [('outer',('K',3,4,6,12)),('inner',('K',7,8,11,12))]:
        p = L.to_blp(s+(k,))
        q = B.M(p)
        records[tag]={'source':k,'M last rows':L.from_blp(q)[10:],
                      'rank of M, old evaluator':L.show(L.V4(L.from_blp(q)))}
    records['BO E prefix'] = [
        {'m':m,'rows':B.length(B.E(B.P_BO,m)),
         'first four rows and steps unchanged': all(x[:4] == y[:4] for x,y in zip(B.E(B.P_BO,m),B.P_BO))}
        for m in range(8)]
    return records


if __name__ == '__main__':
    print(json.dumps({'bound on variable rows':9, 'transient chain lengths':chains(9),
                      'old checks m=0,1,2':old_witnesses(), 'K-free controls through 7':controls(7),
                      'named':named()},indent=2))
