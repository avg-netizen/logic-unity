"""Literal split calls. No failure or infinite path is assumed."""
from pathlib import Path
import sys
from collections import Counter
sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'tracks/A-reflection-algebra/code'))
import blp as b
from i1_moving_frontier import PATS, children


def splits(a):
    rows, steps = a
    n = len(rows)
    typ = b.case(a)
    if typ == 'limit':
        u, v = rows[-1][-3], n
        child = b.E(a, 1)
    elif typ == 'M' and b.copied(a) == b.M(a):
        u, v = rows[-1][-steps[-1]-2:-steps[-1]]
        child = b.M(a)
    else:
        return
    for j in range(u, v):
        r = rows[j-1]
        if len(r) != 6 or r[-3] >= u:
            continue
        J = n + j-u
        t = child[0][J-1]
        d, D = r[-3], t[-3]
        # Strip the copied prefix ending immediately before the donor.
        assert child[0][n-1:J-1] == tuple(
            tuple(x if x < u else x+n-u for x in s) if typ == 'limit'
            else b.ap(s, rows[-1], steps[-1]) for s in rows[u-1:j-1])
        assert J-D == (j-u) + (n-D)
        assert J-D - (j-d) == (n-D) - (u-d)
        yield typ, j, J, d, D, child


def local():
    # W begins with a root, a limit, a pair, and a root. The terminal
    # repeats just the donor. The two widths at addresses 4,5 are 6,4.
    w = b.parse([0,1,2,-1,0,1,2,3,-1,0,1,2,3,4,-2,0,1,2,3,4,5,-3,
                 3,4,5,6,-1,0,1,2,6,7,-2,3,4,5,6,7,8,-3])
    for s, l in [((0,1,2,7,8,9),3), ((6,7,8,9),1)]:
        p = w[0]+(s,), w[1]+(l,)
        assert b.is_blp(p)
        typ, j, J, d, D, v = next(splits(p))
        assert b.is_blp(v)
        print(typ, 'donor', p[0][j-1], 'image', v[0][J-1],
              'old slice', p[0][d-1:j-1], 'new slice', v[0][D-1:J-1])
        # The old prefix drops to floorEntry, whose M child is pure.
        old = b.delete(w)
        assert b.case(old) == 'successor'
        assert b.case(b.delete(old)) == 'M'
        print('old prefix path', [b.case(old), b.case(b.delete(old))])


def floor(cap=80, bound=20000):
    stack = [PATS['five']]
    seen = set(stack)
    pre = set()
    cnt = Counter()
    example = {}
    for _ in range(bound):
        if not stack:
            break
        p = stack.pop()
        for j in range(3, b.length(p)+1):
            a = p[0][:j], p[1][:j]
            if a in pre:
                continue
            pre.add(a)
            for typ, r, R, d, D, v in splits(a):
                row = a[0][r-1]
                key = (typ, 'fixed' if d == D else 'moved',
                       'base' if row[0]==0 else 'high',
                       'grows' if R-D>r-d else 'equal' if R-D==r-d else 'shrinks')
                cnt[key] += 1
                example.setdefault(key, (a[0][-1], row, v[0][R-1]))
        for u in children(p, (1,2)):
            if b.length(u)<=cap and u not in seen:
                stack.append(u)
                seen.add(u)
    print('Floor prefixes', len(pre))
    for key, count in sorted(cnt.items()):
        print(key, count, example[key])


if __name__ == '__main__':
    local()
    floor()
