"""How much each kind of last row grows the pattern, below Floor.F (bounded).

For every distinct transient prefix met among raw descendants, record the
width of the last row, how many names it moves, and length(M X) - length(X).
A child no longer than X replaces the last row by one row; growth happens
only where the difference is positive.

    python3 i1_floor_steps.py NAME [MAXLEN] [NODES]
"""
import sys, collections
from blp import *
from i1_moving_frontier import PATS, children
from i1_row_types import moved

def main():
    name = sys.argv[1]; maxlen = int(sys.argv[2]) if len(sys.argv) > 2 else 100
    nodes = int(sys.argv[3]) if len(sys.argv) > 3 else 60000
    P = PATS[name]; seen = {P}; stack = [P]; seenpre = set(); visited = 0
    stat = collections.defaultdict(list); comp = collections.Counter()
    while stack and visited < nodes:
        p = stack.pop(); visited += 1
        rows, steps = p
        for k in range(3, len(rows) + 1):
            q = (rows[:k], steps[:k])
            if q in seenpre: continue
            seenpre.add(q)
            if case(q) != 'M': continue
            c = copied(q); m = M(q)
            key = (len(rows[k - 1]), steps[k - 1], 'x=0' if rows[k - 1][0] == 0 else 'x=2' if rows[k - 1][0] == 2 else 'x>=3', moved(q))
            stat[key].append(length(m) - length(q))
            comp[(key, length(m) - length(c))] += 1
        for q in children(p, (1, 2)):
            if length(q) > maxlen: continue
            if q not in seen: seen.add(q); stack.append(q)
    print(f'{name}: {visited} descendants, {len(seenpre)} prefixes')
    print('  last row (width, stamp, head, names moved): count, growth min..max, rows added by completion')
    for key, v in sorted(stat.items()):
        cs = sorted({d for (k2, d), n in comp.items() if k2 == key})
        print(f'  {key}: {len(v)}, growth {min(v)}..{max(v)}, completion adds {cs}')

if __name__ == '__main__':
    main()
