"""Frame tests against blp.py. All indices in choices are positive."""
from collections import Counter
from itertools import product
from random import Random
from check2 import base, root, pair, blp, pack, unpack
from packets import ready

stats = Counter()


def ptr(p):
    return (3, (0, 1, 2, p))


def face(a, b):
    return (4, (0, 1, 2, 3, a, b))


def cell(a, b, c, w):
    # Position j of w has address c+j+1. A positive letter is an offset from c.
    return [face(a, b)] + [(3, (a, b, c, c+x)) if x else (2, (a, b, c)) for x in w]


def batch(a, b, w, k):
    return [row for j in range(k+1) for row in cell(a, b, b+1+j*(1+len(w)), w)]


def check(w):
    assert ready(w) and blp.is_blp(pack(w))


def move(w, dry=True):
    p = pack(w)
    assert blp.case(p) == 'M'
    q = blp.M(p)
    assert (blp.copied(p) == q) == dry
    return unpack(q)


def expand(w, m):
    p = pack(w)
    assert blp.case(p) == 'limit' and m >= 1
    return unpack(blp.E(p, m))


def initial():
    t = base + [root, pair(2, 3), pair(2, 3)]
    for i in range(8):
        if i == 3:
            assert t[-2:] == [(2, (5, 7, 8)), pair(8, 9)]
        if i == 4:
            assert t[7] == face(5, 7) and t[-1] == (3, (5, 7, 8, 9, 10))
        t = move(t, dry=i not in (0, 1, 3))
        if i == 4:
            assert t[-1] == face(9, 10)
    assert t[6:] == [ptr(5), face(5, 7), (2, (5, 7, 8)), (3, (5, 7, 8, 9)), ptr(10)]
    assert expand(t, 1) == t[:-1]+[t[-2]]
    return t


def trial(limit, choices, cap):
    t = limit[:-1]+[(3, (5, 7, 8, 10))]
    assert move(t) == limit
    a, b, k, w = 5, 7, 0, [0, 1, 2]
    while True:
        assert t[b-1] == ptr(a) and t[b:] == batch(a, b, w, k)
        check(t)
        if not w:
            stats['empty'] += 1
            u = move(t)
            assert u == t[:-1]+[pair(a, b)]
            u = move(u)
            if not k:
                assert u == t[:b]+[ptr(b)]
                check(u)
                return u
            a, b, k, t = b, len(t), k-1, u
        else:
            u = move(t)
            c = b+1+(1+len(w))*k
            y = c+w[-1]
            if k:
                stats['jump_ptr' if w[-1] else 'jump_root'] += 1
                a, b, k, t = y, len(t), k-1, u
            else:
                assert u == t[:-1]+[ptr(y)]
                m = next(choices, 1)
                if len(u)-1+(2**m-1)*(len(u)-y) > cap:
                    return None
                t = expand(u, m)
                p = w.pop()
                if p == 0:
                    stats['root'] += 1
                    k = 2**m-1
                else:
                    stats['pointer'] += 1
                    tail = w[p-1:]
                    assert tail
                    w.extend(x+j*len(tail) if x >= p else x
                             for j in range(1, 2**m) for x in tail)
        if len(t) > cap:
            return None


def probe(t, branch, depth, cap):
    # Only a finite raw prefix. Neither survival nor hitting a cap decides rank.
    for _ in range(depth):
        p = pack(t)
        kind = blp.case(p)
        if kind == 'zero':
            return 'zero'
        if kind == 'limit':
            m = next(branch, 1)
            if len(t)-1+(2**m-1)*(len(t)-t[-1][1][-1]) > cap:
                return 'cap'
            t = expand(t, m)
        elif kind == 'M':
            q = blp.M(p)
            stats['post_insert'] += int(q != blp.copied(p))
            t = unpack(q)
        else:
            t = t[:-1]
        if len(t) > cap:
            return 'cap'
        check(t)
    return 'depth'


def check_return(t):
    a = len(t)-3
    d = t[a-1][1][-1]
    assert 3 < d < a

    def triple(c):
        return [ptr(d), face(d, c), ptr(c)]

    pre = t[:a-1]
    assert t == pre+triple(a)+[ptr(a+2)]
    u = expand(t, 1)
    assert u == pre+triple(a)+[ptr(a)]
    y = expand(u, 1)
    assert y == pre+triple(a)+triple(a+3)
    check(y)


def main():
    limit = initial()
    rng = Random(742)
    cases = list(product((1, 2), repeat=6))
    cases += [tuple(rng.choices((1, 2, 3), weights=(18, 4, 1), k=22)) for _ in range(64)]
    stops = set()
    for branch in cases:
        t = trial(limit, iter(branch), 550)
        if t is None:
            stats['pre_cap'] += 1
            continue
        stops.add(tuple(t))
        stats['stop'] += 1
    print('initial trace and E(1) checked, frame events', dict(stats))
    sample = trial(limit, iter(()), 550)
    print('least choices, boundary', len(sample), sample[-8:])
    b = len(sample)-1
    a = sample[b-1][1][-1]
    # The second E cuts back into U and shifts b.
    q = expand(expand(sample, 1), 1)
    print('a,b', a, b, 'after E(1), E(1)', q[a-1:])
    assert q[-3:] == [ptr(sample[a-1][1][-1]), face(sample[a-1][1][-1], len(sample)), ptr(len(sample))]
    checks = Counter()
    for stop in sorted(stops):
        check_return(list(stop))
        for seq in [(), (2, 1, 2), (1, 2, 1), (3, 1, 1)]:
            checks[probe(list(stop), iter(seq), 40, 1000)] += 1
    print('distinct boundaries', len(stops), 'post-boundary results', dict(checks),
          'M with insertion', stats['post_insert'])


if __name__ == '__main__':
    main()
