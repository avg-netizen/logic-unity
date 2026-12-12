"""Falsification probe for general_i1 on small valid patterns (2026-12-12).

For every valid pattern with ROWS rows above the base, follow the index-0 raw
path. A pattern is *settled* if, using only single-successor calls (M,
deletion, successor: no limit call), it reaches a pattern that a Lean theorem
ranks: all rows of at most four entries (A-R737), or all rows but the last of
at most four entries (short_prefix_ranked). Then it is ranked itself. The rest
are reported with what was observed: literal repeats of a state, limit calls,
completions, widest row. Bounded evidence only.

    python3 i1_falsification_probe.py ROWS [STEPS] [MAXLEN]
"""
import sys, collections
from blp import *
from i1_small_census import patterns, rawstep

def short(p): return all(len(s) <= 4 for s in p[0])
def short_prefix(p): return all(len(s) <= 4 for s in p[0][:-1])

def probe(p, cap, maxlen):
    seen = set(); det = True; info = dict(limit=0, comp=0, width=0, repeat=False)
    n = 0
    while True:
        if det and short_prefix(p): return 'settled', n, info
        key = p
        if key in seen: info['repeat'] = True; return 'REPEAT', n, info
        seen.add(key)
        c = case(p)
        if c == 'zero': return 'done', n, info
        if c == 'limit': det = False; info['limit'] += 1
        if c == 'M' and M(p) != copied(p): info['comp'] += 1
        info['width'] = max(info['width'], max(len(s) for s in p[0]))
        p, _ = rawstep(p); n += 1
        if n >= cap or length(p) > maxlen: return 'open', n, info

if __name__ == '__main__':
    k = int(sys.argv[1]); cap = int(sys.argv[2]) if len(sys.argv) > 2 else 1500
    maxlen = int(sys.argv[3]) if len(sys.argv) > 3 else 300
    tot = collections.Counter(); opens = []
    for p in patterns(k):
        r, n, info = probe(p, cap, maxlen)
        tot[r] += 1
        if r in ('open', 'REPEAT'): opens.append((p, r, n, info))
    print('rows', k, dict(tot))
    agg = collections.Counter()
    for p, r, n, info in opens:
        agg[('limit' if info['limit'] else 'no-limit', 'completion' if info['comp'] else 'no-completion',
             'width<=5' if info['width'] <= 5 else 'width>=6')] += 1
    for key, c in agg.most_common(): print(' ', c, key)
    for p, r, n, info in opens[:12]:
        print('  ', r, show((p[0][2:], p[1][2:])), info)
