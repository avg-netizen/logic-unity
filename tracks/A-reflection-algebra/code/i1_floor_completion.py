"""Where do completions happen below Floor.F?  (bounded exploration)

Claim tested (A-R793): the only transient step whose completion adds rows is
a pair (z, i, i+1, i+2)/1 at i+1 over a root (x, y, z, i, i+1)/2 at i, and
its child replaces the pair by (x, y, z, i, i+1, i+2)/3 and the cap
(x, y, z, i, i+1, i+2, i+3)/3.  Every other transient step is the plain copy:
child = pattern without its last row, followed by the copied rows.

    python3 i1_floor_completion.py NAME [MAXLEN] [NODES]
"""
import sys, collections
from blp import *
from i1_moving_frontier import PATS, children

def main():
    name = sys.argv[1]; maxlen = int(sys.argv[2]) if len(sys.argv) > 2 else 100
    nodes = int(sys.argv[3]) if len(sys.argv) > 3 else 60000
    P = PATS[name]; seen = {P}; stack = [P]; seenpre = set(); visited = 0
    res = collections.Counter(); bad = []
    while stack and visited < nodes:
        p = stack.pop(); visited += 1
        rows, steps = p
        for k in range(3, len(rows) + 1):
            q = (rows[:k], steps[:k])
            if q in seenpre: continue
            seenpre.add(q)
            if case(q) != 'M': continue
            c = copied(q); m = M(q)
            if m == c: res['plain copy'] += 1; continue
            t, l = q[0][-1], q[1][-1]
            ok = False
            if len(t) == 4 and l == 1 and k >= 4:
                z, i = t[0], t[1]; r = q[0][k - 2]
                if i == k - 1 and len(r) == 5 and q[1][k - 2] == 2 and r[2] == z and r[3:] == (i, i + 1):
                    x, y = r[0], r[1]
                    want = (q[0][:-1] + ((x, y, z, i, i + 1, i + 2), (x, y, z, i, i + 1, i + 2, i + 3)),
                            q[1][:-1] + (3, 3))
                    ok = (m == want)
            if ok: res['pair over its root: limit row and cap'] += 1
            else:
                res['OTHER'] += 1
                if len(bad) < 5: bad.append((q[0][-2:], q[1][-2:], m[0][k - 1:k + 3], m[1][k - 1:k + 3]))
        for q in children(p, (1, 2)):
            if length(q) > maxlen: continue
            if q not in seen: seen.add(q); stack.append(q)
    print(f'{name}: {visited} descendants, {len(seenpre)} prefixes; transient steps:', dict(res))
    for b in bad: print('   other:', b)

if __name__ == '__main__':
    main()
