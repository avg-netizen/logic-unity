"""Which transient rows below a pattern move a reference?

`RawRelativeMoving.moving_under` (A-R790): to rank a valid complete P it
suffices to rank each transient X among the raw descendants of P and their
prefixes, over a ranked strict prefix, when the last row of X is not affine.
This script walks raw descendants of P (limit calls with a few indices),
looks at every prefix once, and tabulates the non-affine transient last rows
by shape.  Bounded exploration: a map of what occurs early, not a proof and
not a census of `Under P`.

    python3 i1_moving_frontier.py NAME [NODES] [MAXLEN]
NAME: bo | five | pair
"""
import sys, collections
from blp import *

PATS = {
 'bo': P_BO,
 'five': parse([0,1,2,-1,0,1,2,3,-1,0,1,2,3,4,-2,2,3,4,5,-1,0,1,2,3,5,6,-3]),
 'pair': parse([0,1,2,-1,0,1,2,3,-1,0,1,2,3,4,-2,2,3,4,5,-1,2,3,5,6,-1]),
}

def children(p, idx):
    c = case(p)
    if c == 'zero': return []
    if c in ('del', 'successor'): return [delete(p)]
    if c == 'M': return [M(p)]
    return [E(p, m) for m in idx]

def affine(p):
    rows = p[0]; t, l = rows[-1], p[1][-1]
    a, b = t[-l - 2], t[-l - 1]
    return a >= 3 and all(x < t[0] or x >= a for s in rows[a - 1:b - 1] for x in s)

def sig(p):
    rows, steps = p; t, l = rows[-1], steps[-1]
    a, b = t[-l - 2], t[-l - 1]
    movers = sorted({x for s in rows[a - 1:b - 1] for x in s if t[0] <= x < a})
    widths = sorted({(len(s), k) for s, k in zip(rows[a - 1:b - 1], steps[a - 1:b - 1])
                     if any(t[0] <= x < a for x in s)})
    head = 'h<3' if t[0] < 3 else 'h>=3'
    if movers == [t[0]]:
        d = t[l]
        mv = 'head->cut' if d == a else 'head->above' if d > a else 'head->below'
    else:
        mv = '%d names' % len(movers)
    return (len(t), l, head, 'lo<3' if a < 3 else 'lo>=3', mv,
            tuple(widths))

def main():
    name = sys.argv[1]
    nodes = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
    maxlen = int(sys.argv[3]) if len(sys.argv) > 3 else 60
    P = PATS[name]; assert is_blp(P)
    seen = {P}; stack = [P]; seenpre = set()
    cnt = collections.Counter(); ex = {}; kinds = collections.Counter()
    visited = 0; cut = 0
    while stack and visited < nodes:
        p = stack.pop(); visited += 1
        rows, steps = p
        for k in range(3, len(rows) + 1):
            q = (rows[:k], steps[:k])
            if q in seenpre: continue
            seenpre.add(q)
            c = case(q); kinds[c] += 1
            if c == 'M':
                if affine(q): kinds['M affine'] += 1
                else:
                    s = sig(q); cnt[s] += 1; ex.setdefault(s, q)
        for q in children(p, (1, 2)):
            if length(q) > maxlen: cut += 1; continue
            if q not in seen: seen.add(q); stack.append(q)
    print(f'{name}: visited {visited} descendants, {len(seenpre)} distinct prefixes, '
          f'{cut} children beyond length {maxlen}, stack left {len(stack)}')
    print('prefix cases:', dict(kinds))
    print('non-affine transient last rows by (width, stamp, head, lower cut, moved names, '
          'moved-from row shapes):')
    by = collections.Counter()
    for s, n in cnt.items(): by[s[4]] += n
    print('by moved names:', dict(by))
    for s, n in cnt.most_common():
        q = ex[s]
        print(f'  {n:7d}  {s}   e.g. last row {q[0][-1]}/{q[1][-1]} at {length(q)}')

if __name__ == '__main__':
    main()
