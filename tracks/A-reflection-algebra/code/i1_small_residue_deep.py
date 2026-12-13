"""Residue of the deep small-pattern census (2026-12-13).

Follow single-successor calls (deletion, successor, M) from every valid
pattern with ROWS rows above the base. Stop at:
  done   the base: a complete finite computation of the rank;
  S/C/R  a pattern ranked by a Lean class (transcriptions of i1_residue.py);
  F      a forest pattern in depth-first order (raw_theorem_O), my transcription;
  limit  a limit pattern in none of those classes;
  cap    step or length cap.
Reports counts and the distinct residual limit patterns with multiplicity.

    python3 i1_small_residue_deep.py ROWS [STEPS] [MAXLEN] [PROCS]
"""
import sys, collections, multiprocessing
from blp import *
from i1_small_census import patterns
from i1_residue import settled

def forest(p):
    path = []  # rightmost branch, row indices (1-based)
    for i, (s, l) in enumerate(zip(*p), start=1):
        if i <= 2: continue
        if len(s) == 5 and s[:3] == (0, 1, 2) and l == 2: path = [i]
        elif len(s) == 6 and s[:3] == (0, 1, 2) and l == 3 and s[3] in path:
            path = path[:path.index(s[3]) + 1] + [i]
        else: return False
    return True

def run(args):
    p0, cap, maxlen = args
    p = p0; n = 0
    while True:
        c = case(p)
        if c == 'zero': return ('done', n, p0, None)
        w = settled(p) or ('F' if forest(p) else None)
        if w: return (w, n, p0, None)
        if c == 'limit': return ('limit', n, p0, p)
        p = M(p) if c == 'M' else delete(p)
        n += 1
        if n >= cap or length(p) > maxlen: return ('cap', n, p0, p)

def sh(p): return show((p[0][2:], p[1][2:]))

if __name__ == '__main__':
    k = int(sys.argv[1]); cap = int(sys.argv[2]) if len(sys.argv) > 2 else 300000
    maxlen = int(sys.argv[3]) if len(sys.argv) > 3 else 3000
    procs = int(sys.argv[4]) if len(sys.argv) > 4 else 12
    with multiprocessing.Pool(procs) as pool:
        res = pool.map(run, [(p, cap, maxlen) for p in patterns(k)], chunksize=8)
    print('rows', k, 'patterns', len(res), dict(collections.Counter(r[0] for r in res)), 'caps', cap, maxlen)
    lim = collections.Counter(r[3] for r in res if r[0] == 'limit')
    first = {}
    for r in res:
        if r[0] == 'limit': first.setdefault(r[3], r[2])
    print('distinct residual limit patterns:', len(lim))
    for q, c in sorted(lim.items(), key=lambda t: (length(t[0]), -t[1])):
        print(' ', c, '|', sh(q), '| from e.g.', sh(first[q]))
    caps = [r for r in res if r[0] == 'cap']
    print('capped:', len(caps))
    for r in caps: print(' ', r[1], '|', sh(r[2]), '| length at cap', length(r[3]), '| widest', max(len(s) for s in r[3][0]))
