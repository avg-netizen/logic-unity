"""Row types among the raw descendants of a pattern (bounded exploration).

For each start pattern, walk raw descendants (limit calls with indices 1,2,
patterns up to MAXLEN rows) and record the type of every row met:
(width, stamp, head class).  Also record, for transient prefixes, how many
names the last row moves.  A map, not a proof.

    python3 i1_row_types.py NAME [MAXLEN] [NODES]
"""
import sys, collections
from blp import *
from i1_moving_frontier import PATS, children

def rtype(s, l):
    h = '0' if s[0] == 0 else ('2' if s[0] < 3 else '3+')
    return (len(s), l, h)

def moved(p):
    rows = p[0]; t, l = rows[-1], p[1][-1]
    a, b = t[-l - 2], t[-l - 1]
    return len({x for s in rows[a - 1:b - 1] for x in s if t[0] <= x < a})

def main():
    name = sys.argv[1]; maxlen = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    nodes = int(sys.argv[3]) if len(sys.argv) > 3 else 200000
    P = PATS[name]; seen = {P}; stack = [P]; types = collections.Counter()
    mv = collections.Counter(); seenpre = set(); visited = cut = 0; first = {}
    while stack and visited < nodes:
        p = stack.pop(); visited += 1
        rows, steps = p
        for k in range(3, len(rows) + 1):
            q = (rows[:k], steps[:k])
            if q in seenpre: continue
            seenpre.add(q)
            ty = rtype(rows[k - 1], steps[k - 1]); types[ty] += 1
            first.setdefault(ty, q)
            if case(q) == 'M': mv[moved(q)] += 1
        for q in children(p, (1, 2)):
            if length(q) > maxlen: cut += 1; continue
            if q not in seen: seen.add(q); stack.append(q)
    print(f'{name} maxlen {maxlen}: {visited} descendants, {len(seenpre)} prefixes, '
          f'{cut} cut, stack {len(stack)}')
    print('  names moved by transient last rows:', dict(sorted(mv.items())))
    for ty, n in sorted(types.items()):
        q = first[ty]
        print(f'  {ty}: {n}   first: {q[0][-1]}/{q[1][-1]} at {length(q)}')

if __name__ == '__main__':
    main()
