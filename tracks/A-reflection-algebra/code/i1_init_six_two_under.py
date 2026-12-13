"""(6,2) terminals in Under initChild, with prefix cuts (2026-12-13; check of Gemini G6(a)).

Random walks below the first M child of p_init that mix raw calls (limit index
1..3) with cuts to a proper prefix containing the base. Every tape met is in
`Under initChild`. For each tape whose last row is a six-entry row of step 2:
head class, number of copied rows, blocked or not, completion or plain; for a
completing call the shape of the single copied row and the completion set.
Uses blp.py (not Gemini's engine). Bounded sample.

    python3 i1_init_six_two_under.py WALKS STEPS [SEED]
"""
import sys, random, collections
from blp import *

Z = ((0, 1, 2), (0, 1, 2, 3))
ROWS = [((0,1,2,3,4),2),((0,1,2,3,4,5),2),((0,1,2,3,5,6),3),((0,1,2,3,5,6,7),3),((3,5,6,7,8),2),((3,5,6,7,8,9),2)]
P0 = (Z + tuple(r for r, _ in ROWS), (1, 1) + tuple(l for _, l in ROWS))

def cut(p, k): return (p[0][:k], p[1][:k])

if __name__ == '__main__':
    walks, steps = int(sys.argv[1]), int(sys.argv[2])
    rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 5)
    assert is_blp(P0)
    tot = collections.Counter(); maxc = collections.Counter(); comp = collections.Counter(); seen = 0
    for _ in range(walks):
        p = P0
        for _ in range(steps):
            c = case(p)
            if c == 'zero': break
            s, l = p[0][-1], p[1][-1]
            if len(s) == 6 and l == 2:
                seen += 1
                lo, hi = s[-4], s[-3]
                h = 'head 0' if s[0] == 0 else 'head 1' if s[0] == 1 else 'head 2' if s[0] == 2 else 'head>=3'
                cp = copied(p)
                if cp is None: tot[(h, 'blocked')] += 1
                else:
                    completes = M(p) != cp
                    n = hi - lo
                    tot[(h, 'one row' if n == 1 else 'several rows', 'completion' if completes else 'plain')] += 1
                    maxc[h] = max(maxc[h], n)
                    if completes:
                        src = p[0][lo - 1]
                        comp[(n, len(src), p[1][lo - 1], length(M(p)) - length(cp))] += 1
            r = rng.random()
            if r < 0.25 and length(p) > 3: p = cut(p, rng.randrange(3, length(p)))
            elif c == 'limit': p = E(p, rng.choice([1, 1, 2, 3]))
            elif c == 'M': p = M(p)
            else: p = delete(p)
            if length(p) > 500: p = cut(p, rng.randrange(3, 200))
    print('(6,2) terminals:', seen)
    for k, v in sorted(tot.items(), key=lambda t: -t[1]): print(' ', v, k)
    print('largest copied span by head:', dict(maxc))
    print('completing calls (copied rows, source width, source step, rows inserted):', dict(comp))
