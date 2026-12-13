"""Re-check of the fourth Gemini memo (2026-12-13): among patterns below
Floor.F that end in a seven-entry cap (x,y,z,i,i+1,i+2,i+3)/3, does the
copied interval [z, i) ever contain a second entry (x,y,r,r+1)/1 under the
same link (x,y)?  ("No-Sibling-In-Cap".)  Bounded search with blp.py over
raw descendants and prefixes; independent of the memo's script.

    python3 i1_gemini_check4_2026_12_13.py [MAXLEN] [NODES]
"""
import sys
from blp import *
from i1_moving_frontier import PATS

def kids(p, idx=(1, 2, 3)):
    c = case(p)
    if c == 'zero': return []
    if c in ('del', 'successor'): return [delete(p)]
    if c == 'M': return [M(p)]
    return [E(p, m) for m in idx]

def main():
    maxlen = int(sys.argv[1]) if len(sys.argv) > 1 else 44
    nodes = int(sys.argv[2]) if len(sys.argv) > 2 else 200000
    for name, start in (('Floor.F', PATS['five']),
                        ('bare 3', parse([0,1,2,-1,0,1,2,3,-1,0,1,2,3,4,-2,2,3,4,5,-1,0,1,2,5,6,-2,2,5,6,7,-1,0,1,2,7,8,-2,2,7,8,9,-1]))):
        seen = {start}; stack = [start]; n = caps = sib = sibany = 0; ex = None
        while stack and n < nodes:
            p = stack.pop(); n += 1
            rows, steps = p; t = rows[-1]
            if len(t) == 7 and steps[-1] == 3:
                caps += 1
                x, y, z, i = t[0], t[1], t[2], t[3]
                if any(len(r) == 4 and r[:2] == (x, y) and z < r[2] < i for r in rows[z - 1:i - 1]):
                    sib += 1; ex = ex or p
                if any(len(r) == 4 and r[:2] == (x, y) and r[2] != z for r in rows[2:]):
                    sibany += 1
            cs = kids(p) + [(rows[:k], steps[:k]) for k in range(3, len(rows))]
            for q in cs:
                if length(q) <= maxlen and q not in seen: seen.add(q); stack.append(q)
        print(f'{name}: visited {n} (length <= {maxlen}); caps {caps}; caps copying a second entry under their link: {sib}; '
              f'caps whose pattern has another entry under that link anywhere: {sibany}')
        if ex: print('   example:', show(ex)[-400:])

if __name__ == '__main__':
    main()
