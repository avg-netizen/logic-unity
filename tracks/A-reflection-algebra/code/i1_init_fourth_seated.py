"""Are all six-entry step-2 rows under initChild relocated copies of the fourth row? (2026-12-13)

The fourth row of p_init is F = (0,1,2,3,4,5)/2 at row 4, above the root
(0,1,2,3,4)/2 at row 3. A *seated fourth* at row n is (h,b,c,n-1,n,n+1)/2 with
the row below equal to (h,b,c,n-1,n)/2. Walks as in i1_init_six_two_under.py
(raw calls and prefix cuts). Every six-entry step-2 row of every tape met is
tested, wherever it stands. For terminal ones the copied span is compared with
rows c..n-2, and the completing case with a single seven-entry source.
Bounded sample.

    python3 i1_init_fourth_seated.py WALKS STEPS [SEED]
"""
import sys, random, collections
from blp import *
from i1_init_six_two_under import P0, cut

if __name__ == '__main__':
    walks, steps = int(sys.argv[1]), int(sys.argv[2])
    rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 11)
    st = collections.Counter(); bad = []; trip = collections.Counter()
    for _ in range(walks):
        p = P0
        for _ in range(steps):
            c = case(p)
            if c == 'zero': break
            rows, ls = p
            for i, (s, l) in enumerate(zip(rows, ls)):
                if len(s) == 6 and l == 2:
                    n = i + 1
                    ok = s[3] == n - 1 and rows[i - 1] == s[:3] + (n - 1, n) and ls[i - 1] == 2
                    st['seated' if ok else 'NOT seated'] += 1
                    if not ok and len(bad) < 5: bad.append((n, s, rows[i - 1]))
                    if ok: trip['c=b+1' if s[2] == s[1] + 1 else 'c>b+1'] += 1
            s, l = rows[-1], ls[-1]
            if len(s) == 6 and l == 2 and copied(p) is not None:
                n = length(p)
                st['terminal: span is rows c..n-2' if (s[-4], s[-3]) == (s[2], n - 1) else 'terminal: other span'] += 1
            r = rng.random()
            if r < 0.25 and length(p) > 3: p = cut(p, rng.randrange(3, length(p)))
            elif c == 'limit': p = E(p, rng.choice([1, 1, 2, 3]))
            elif c == 'M': p = M(p)
            else: p = delete(p)
            if length(p) > 500: p = cut(p, rng.randrange(3, 200))
    print(dict(st)); print('base triples of seated fourths:', dict(trip)); print('examples not seated:', bad)
