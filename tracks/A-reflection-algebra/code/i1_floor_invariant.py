"""A candidate row-grammar invariant for the raw descendants of Floor.F.

Inv(P): every row at address k >= 3 has one of the shapes
  W4  (x, y, k, k+1)/1
  W5  (x, y, z, k, k+1)/2
  W6  (x, y, z, j, k, k+1)/3
  W7  (x, y, z, k-2, k-1, k, k+1)/3
and for W5, W6, W7 the triple (x, y, z) is (0, 1, 2), or row y is a W6 row and
row z is a W4 row.

Two tests, both bounded:
  reach  Inv holds on every prefix of every sampled raw descendant of NAME.
  local  enumerate all valid patterns with K rows above the base that satisfy
         Inv, take their raw children (limit calls with 2 and 4 copies), and
         report children that violate Inv.  A violation means Inv alone is not
         closed under raw steps and must be strengthened before a proof.

    python3 i1_floor_invariant.py reach NAME [MAXLEN] [NODES]
    python3 i1_floor_invariant.py local K
"""
import sys, collections
from blp import *
from i1_moving_frontier import PATS
from i1_small_census import rows_at

def shape(rows, steps, k):
    s, l = rows[k - 1], steps[k - 1]; n = len(s)
    if n == 4 and l == 1 and s[2:] == (k, k + 1): return 'W4'
    if n == 5 and l == 2 and s[3:] == (k, k + 1): return 'W5'
    if n == 6 and l == 3 and s[4:] == (k, k + 1): return 'W6'
    if n == 7 and l == 3 and s[3:] == (k - 2, k - 1, k, k + 1): return 'W7'
    return None

def row_ok(rows, steps, k):
    sh = shape(rows, steps, k)
    if sh is None: return False
    if sh == 'W4': return True
    x, y, z = rows[k - 1][:3]
    if (x, y, z) == (0, 1, 2): return True
    return y >= 3 and z >= 3 and shape(rows, steps, y) == 'W6' and shape(rows, steps, z) == 'W4'

def inv(p):
    rows, steps = p
    return all(row_ok(rows, steps, k) for k in range(3, len(rows) + 1))

def kids(p):
    c = case(p)
    if c == 'zero': return []
    if c in ('del', 'successor'): return [delete(p)]
    if c == 'M': return [M(p)]
    return [E(p, 2), E(p, 4)]

def reach(name, maxlen, nodes):
    P = PATS[name]; seen = {P}; stack = [P]; n = bad = 0
    while stack and n < nodes:
        p = stack.pop(); n += 1
        if not inv(p):
            bad += 1
            if bad <= 3: print('  violation:', show(p)[-300:])
        for q in kids(p):
            if length(q) <= maxlen and q not in seen: seen.add(q); stack.append(q)
    print(f'reach {name}: {n} descendants to length {maxlen}, {bad} violate Inv')

def local(K):
    def go(p, i):
        if i == 3 + K:
            yield p; return
        for s, l in rows_at(i):
            q = (p[0] + (s,), p[1] + (l,))
            if row_ok(q[0], q[1], i): yield from go(q, i + 1)
    tot = bad = 0; cases = collections.Counter(); ex = []
    for p in go(ZERO, 3):
        tot += 1; c = case(p); cases[c] += 1
        for q in kids(p):
            if not inv(q):
                bad += 1
                if len(ex) < 6: ex.append((p, q))
                break
    print(f'local K={K}: {tot} Inv patterns, cases {dict(cases)}, {bad} have a child outside Inv')
    for p, q in ex:
        rows, steps = q
        k = next(k for k in range(3, len(rows) + 1) if not row_ok(rows, steps, k))
        print('   from', ' '.join('%s/%d' % (','.join(map(str, s)), l) for s, l in zip(p[0][2:], p[1][2:])))
        print('     child row %d: %s/%d' % (k, rows[k - 1], steps[k - 1]))

if __name__ == '__main__':
    if sys.argv[1] == 'reach':
        reach(sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else 100, int(sys.argv[4]) if len(sys.argv) > 4 else 40000)
    else:
        local(int(sys.argv[2]))
