"""Row grammar among raw descendants of Floor.F (bounded exploration).

Each row is described by its width/stamp and by what its leading entries
point at.  Conjectured forms, for a level with base triple (p, p+1, r):
  E  (p,p+1,r,r+1)/1 at r            entry of a segment under root p
  R  (p,p+1,r,i,i+1)/2 at i          root
  P  (r,i,i+1,i+2)/1 at i+1          pair over the root at i
  L  (p,p+1,r,j,i,i+1)/3 at i        limit row, j < i
  C  (p,p+1,r,j,j+1,j+2,j+3)/3 at j+2  cap
The script reports every row that does not fit, and the kinds of the rows
the base triple points at.

    python3 i1_floor_grammar.py NAME [MAXLEN] [NODES]
"""
import sys, collections
from blp import *
from i1_moving_frontier import PATS, children

def kind(rows, steps, k):
    """Kind of the row at 1-based address k inside the pattern."""
    s, l = rows[k - 1], steps[k - 1]; n = len(s)
    if k == 1: return 'b1'
    if n == 4 and l == 1:
        if s[1] == s[0] + 1 and s[2] == k: return 'E'
        if s[1] == k - 1 and s[2] == k: return 'P'
        return '?4'
    if n == 5 and l == 2 and s[1] == s[0] + 1 and s[3] == k: return 'R'
    if n == 6 and l == 3 and s[1] == s[0] + 1 and s[4] == k and s[3] < k: return 'L'
    if n == 7 and l == 3 and s[1] == s[0] + 1 and s[3:] == (k - 2, k - 1, k, k + 1): return 'C'
    return '?%d/%d' % (n, l)

def kind0(rows, steps, k):
    return 'w%d' % len(rows[k - 1])

def main():
    name = sys.argv[1]; maxlen = int(sys.argv[2]) if len(sys.argv) > 2 else 80
    nodes = int(sys.argv[3]) if len(sys.argv) > 3 else 60000
    P = PATS[name]; seen = {P}; stack = [P]; seenpre = set(); visited = 0
    sig = collections.Counter(); ex = {}
    while stack and visited < nodes:
        p = stack.pop(); visited += 1
        rows, steps = p
        for k in range(3, len(rows) + 1):
            q = (rows[:k], steps[:k])
            if q in seenpre: continue
            seenpre.add(q)
            s = rows[k - 1]
            def K(a): return 'lo%d' % a if a < 3 else kind0(rows, steps, a)
            n = len(s); a = k
            if n == 4:
                g = ('w4', 'x:' + K(s[0]), 'y:' + (K(s[1]) if s[1] != a - 1 else 'prev=' + K(s[1])),
                     'y=x+1' if s[1] == s[0] + 1 else '', 'ok' if s[2:] == (a, a + 1) else 'BAD')
            elif n == 5:
                g = ('w5', 'x:' + K(s[0]), 'y:' + K(s[1]), 'z:' + K(s[2]),
                     ('y=x+1 ' if s[1] == s[0] + 1 else '') + ('z=y+1' if s[2] == s[1] + 1 else ''),
                     'ok' if s[3:] == (a, a + 1) else 'BAD')
            elif n == 6:
                g = ('w6', 'x:' + K(s[0]), 'y:' + K(s[1]), 'z:' + K(s[2]), 'j:' + K(s[3]) + ('(prev)' if s[3] == a - 1 else ''),
                     ('y=x+1 ' if s[1] == s[0] + 1 else '') + ('z=y+1' if s[2] == s[1] + 1 else ''),
                     'ok' if s[4:] == (a, a + 1) else 'BAD')
            elif n == 7:
                g = ('w7', 'x:' + K(s[0]), 'y:' + K(s[1]), 'z:' + K(s[2]), 'j:' + K(s[3]),
                     ('y=x+1 ' if s[1] == s[0] + 1 else '') + ('z=y+1' if s[2] == s[1] + 1 else ''),
                     'ok' if s[3:] == (a - 2, a - 1, a, a + 1) else 'BAD')
            else:
                g = ('w%d' % n, str(s))
            sig[g] += 1; ex.setdefault(g, (s, steps[k - 1], k))
        for q in children(p, (1, 2)):
            if length(q) > maxlen: continue
            if q not in seen: seen.add(q); stack.append(q)
    print(f'{name}: {visited} descendants, {len(seenpre)} prefixes')
    for g, n in sorted(sig.items(), key=lambda x: (x[0][0], -x[1])):
        s, l, k = ex[g]
        print(f'  {n:7d} {g}   e.g. {s}/{l} at {k}')

if __name__ == '__main__':
    main()
