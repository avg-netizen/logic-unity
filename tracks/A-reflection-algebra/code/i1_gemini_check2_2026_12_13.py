"""Re-check of the second Gemini memo (2026-12-13): the five-row pattern
P5 = base, (0,1,2,3,4)/2, (0,1,2,3,4,5)/3, (3,4,5,6)/1 is never a proper
prefix of a pattern below Floor.F.  Bounded search with blp.py (raw
descendants and all their prefixes), independent of the memo's scripts.
Also counts cap patterns whose raw case is not M, and patterns holding two
entries under one link.

    python3 i1_gemini_check2_2026_12_13.py [MAXLEN] [NODES]
"""
import sys
from blp import *
from i1_moving_frontier import PATS

P5 = parse([0,1,2,-1,0,1,2,3,-1,0,1,2,3,4,-2,0,1,2,3,4,5,-3,3,4,5,6,-1])

def kids(p, idx=(1, 2, 3, 4)):
    c = case(p)
    if c == 'zero': return []
    if c in ('del', 'successor'): return [delete(p)]
    if c == 'M': return [M(p)]
    return [E(p, m) for m in idx]

def main():
    maxlen = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    nodes = int(sys.argv[2]) if len(sys.argv) > 2 else 150000
    F = PATS['five']; seen = {F}; stack = [F]; n = 0
    ext = dead = caps = sib = exact = 0
    while stack and n < nodes:
        p = stack.pop(); n += 1
        rows, steps = p
        if rows[:5] == P5[0] and steps[:5] == P5[1]:
            if len(rows) > 5: ext += 1
            else: exact += 1
        if len(rows[-1]) == 7:
            caps += 1
            if case(p) != 'M': dead += 1
        ent = [r[:2] for r in rows[2:] if len(r) == 4 and r[1] != r[2] - 1]
        if len(ent) != len(set(ent)): sib += 1
        cs = kids(p)
        for k in range(3, len(rows)):          # base-containing prefixes
            cs.append((rows[:k], steps[:k]))
        for q in cs:
            if length(q) <= maxlen and q not in seen: seen.add(q); stack.append(q)
    print(f'visited {n} members of Under Floor.F (length <= {maxlen}); stack left {len(stack)}')
    print(f'P5 itself met: {exact}; proper extensions of P5: {ext}')
    print(f'cap-terminated patterns: {caps}; of them not transient: {dead}')
    print(f'patterns with two entries under one link: {sib}')

if __name__ == '__main__':
    main()
