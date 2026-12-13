"""Bounded tests of the stack grammar. Run from the repository root."""
import collections
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[3]/'tracks/A-reflection-algebra/code'))
from blp import ZERO, case, M, copied, length
from i1_floor_invariant import kids
from i1_moving_frontier import children, PATS


def choices(p, omit):
    n = length(p) + 1
    links, levels, aims = set(), {(0, 1, 2)}, set()
    pair = None
    for k, r in enumerate(p[0][2:], 3):
        pair = None
        if len(r) == 4:
            if r[:2] not in links:
                continue
            levels.add(r[:3])
        elif len(r) == 5:
            pair = ((r[2], k, k+1, k+2), 1)
        elif len(r) == 6:
            j = r[3]
            if omit != 'levels':
                levels = {t for t in levels if t[2] < j}
            if omit != 'links':
                links = {t for t in links if t[1] < j}
            if omit != 'aims':
                aims = {i for i in aims if i <= j}
            links.add((j, k))
        else:
            return
        aims.add(k)
    if pair:
        yield pair
    for t in links:
        yield t+(n, n+1), 1
    for t in levels:
        yield t+(n, n+1), 2
        for j in aims:
            if t[2] < j:
                yield t+(j, n, n+1), 3


def extensions(p, omit):
    yield from choices(p, omit)
    if len(p[0][-1]) == 6 and len(p[0][-2]) == 5:
        k = length(p)
        t = p[0][-2][:3]
        if p[0][-1][:-2] == t+(k-1,):
            yield t+(k-1,k,k+1,k+2), 3


def append(p, s, l):
    return p[0]+(s,), p[1]+(l,)


def local(k, p=ZERO, omit=None):
    if not k:
        yield p
    else:
        for s, l in extensions(p, omit):
            yield from local(k-1, append(p, s, l), omit)


def reach(n, size):
    stack = [PATS['five']]
    seen = set(stack)
    while stack and n:
        p = stack.pop()
        yield p
        n -= 1
        for q in children(p,(1,2)):
            if length(q)<=size and q not in seen:
                stack.append(q)
                seen.add(q)


def check(p, k, omit=None):
    for h in range(k, length(p)):
        q = p[0][:h], p[1][:h]
        assert (p[0][h],p[1][h]) in extensions(q, omit), (p,h+1)


def weaken(limit):
    """First closure failure for each disabled gate, if one is found."""
    for omit in ('levels', 'links', 'aims'):
        try:
            for k in range(1, limit+1):
                for p in local(k, omit=omit):
                    for q in kids(p):
                        check(q, length(p)-1, omit)
        except AssertionError as error:
            print(omit, 'k', k, 'source', p, 'failed child and address', error)
        else:
            print(omit, 'no failure through', limit)


if __name__ == '__main__':
    mode, *args = sys.argv[1:]
    if mode == 'weaken':
        weaken(int(args[0]))
        sys.exit()
    samples = {'local': local, 'reach': reach}[mode](*map(int, args))
    c = collections.Counter()
    for p in samples:
        if mode=='reach':
            check(p,2)
        for q in kids(p):
            try:
                check(q,length(p)-1)
            except AssertionError:
                print('source',p)
                raise
        c[case(p),len(p[0][-1]),length(M(p))-length(copied(p)) if case(p)=='M' else 0]+=1
    print(sum(c.values()), dict(c))
