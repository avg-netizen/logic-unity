"""Census of small valid literal patterns for general I-1 (2026-12-12).

Enumerates every valid pattern with a given number of rows above the base and
follows the raw path that always takes index 0 (E(1) at limits). Reports which
patterns do not reach the base within the step and length caps, by the shapes
of their rows. Bounded evidence only: a capped run is not a divergence proof.

    python3 i1_small_census.py ROWS [STEPS] [MAXLEN]
"""
import sys, itertools, collections
from blp import *

def steps_for(n):
    if n % 2 == 1: return [(n - 1) // 2]
    if n == 4: return [1]
    return [n // 2, n // 2 - 1]

def rows_at(i):
    out = []
    for size in range(1, i + 1):
        for pre in itertools.combinations(range(i), size):
            s = pre + (i, i + 1)
            for l in steps_for(len(s)):
                out.append((s, l))
    return out

def patterns(k):
    def go(p, i):
        if i == 3 + k:
            yield p; return
        for s, l in rows_at(i):
            yield from go((p[0] + (s,), p[1] + (l,)), i + 1)
    yield from go(ZERO, 3)

def rawstep(p):
    c = case(p)
    if c == 'zero': return None, c
    if c in ('del', 'successor'): return delete(p), c
    if c == 'M': return M(p), c
    return E(p, 1), c

def run(p, cap, maxlen):
    n = 0; ms = 0
    while True:
        q, c = rawstep(p)
        if q is None: return 'done', n, ms
        if c == 'M': ms += 1
        n += 1; p = q
        if n >= cap: return 'steps', n, ms
        if length(p) > maxlen: return 'long', n, ms

def shape(p):
    return ' '.join('%d/%d' % (len(s), l) for s, l in zip(p[0][2:], p[1][2:]))

if __name__ == '__main__':
    k = int(sys.argv[1]); cap = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
    maxlen = int(sys.argv[3]) if len(sys.argv) > 3 else 300
    tot = collections.Counter(); hard = collections.Counter(); ex = {}; worst = (0, None)
    for p in patterns(k):
        assert is_blp(p)
        r, n, ms = run(p, cap, maxlen)
        tot[r] += 1
        if r != 'done':
            hard[shape(p)] += 1; ex.setdefault(shape(p), p)
        elif n > worst[0]: worst = (n, p)
    print('rows', k, dict(tot))
    print('longest finished:', worst[0], show(worst[1]) if worst[1] else '')
    for sh, c in hard.most_common(40):
        print(c, '|', sh, '|', show((ex[sh][0][2:], ex[sh][1][2:])))
