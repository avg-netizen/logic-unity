"""Residue of the small-pattern census after the theorems of 2026-12-12.

A pattern is settled if single-successor calls (no limit call) lead it to a
pattern ranked by a Lean theorem:
  S  short_prefix_ranked  (all rows but the last have at most four entries)
  C  colored_ranked       (AstraA8: clean with a colouring)
  T  top_ranked           (AstraA8: coloured clean prefix, last row transient,
                           copy respects colours)   [all-true colouring only]
  R  root_pair_ranked     (AstraA7: four-entry rows, a root at y, (2,y,y+1,y+2)/1)
Python transcriptions of the Lean predicates; bounded evidence only.

    python3 i1_residue.py ROWS [STEPS] [MAXLEN]
"""
import sys, collections
from blp import *
from i1_small_census import patterns, rawstep

def hd(s): return s[0]
def cutlo(s, l): return s[-(l + 2)]
def src(s, l): return s[-3] if hd(s) < 3 else cutlo(s, l)
def suitable_row(s): return len(s) > 3 and len(s) % 2 == 1
def nice(s, l):
    if len(s) == 5 and s[:3] == (0, 1, 2) and l == 2: return True
    if len(s) == 6 and s[:3] == (0, 1, 2) and l == 3 and s[3] >= 3: return True
    return hd(s) >= 3 and not suitable_row(s)
def clean(p): return all(nice(s, l) for s, l in zip(*p) if s[-2] >= 3)
def dest(s, l, x): return s[s.index(x) + l] if s.index(x) + l < len(s) else 0
def colored(p):
    if not clean(p): return False
    rows = list(zip(*p))
    true = set()
    for s, l in rows:
        true.add(src(s, l))
        if hd(s) >= 3:
            for x in s:
                if x < cutlo(s, l) and dest(s, l, x) == cutlo(s, l): true.add(x)
    C = lambda x: x in true
    for s, l in rows:
        if not C(src(s, l)): return False
        if hd(s) >= 3:
            for x in s:
                if x < cutlo(s, l):
                    if C(dest(s, l, x)) != C(x): return False
                    if C(x) and dest(s, l, x) != cutlo(s, l): return False
    return True
def root_pair(p):
    rows = list(zip(*p)); n = len(rows)
    if n < 4: return False
    y = n - 1
    if rows[-1] != ((2, y, y + 1, y + 2), 1) or rows[-2] != ((0, 1, 2, y, y + 1), 2): return False
    return all(len(s) == 4 for s, l in rows[2:-2])
def short_prefix(p): return all(len(s) <= 4 for s in p[0][:-1])
def settled(p):
    if short_prefix(p): return 'S'
    if colored(p): return 'C'
    if root_pair(p): return 'R'
    return None

def probe(p, cap, maxlen):
    info = dict(limit=0, comp=0, width=0); n = 0; det = True
    while True:
        if det:
            w = settled(p)
            if w: return w, n, info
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
    tot = collections.Counter(); agg = collections.Counter(); heads = collections.Counter(); ex = {}
    for p in patterns(k):
        r, n, info = probe(p, cap, maxlen)
        tot[r] += 1
        if r == 'open':
            key = ('limit' if info['limit'] else 'no-limit', 'completion' if info['comp'] else 'no-completion',
                   'width<=5' if info['width'] <= 5 else 'width>=6')
            agg[key] += 1; ex.setdefault(key, p)
            heads['clean' if clean(p) else 'not clean'] += 1
    print('rows', k, dict(tot)); print(' ', dict(heads))
    for key, c in agg.most_common(): print(' ', c, key, '| e.g.', show((ex[key][0][2:], ex[key][1][2:])))
