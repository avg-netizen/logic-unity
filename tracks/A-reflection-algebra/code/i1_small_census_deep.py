"""Deep rerun of the small-pattern census for general I-1 (2026-12-13).

For every valid pattern with ROWS rows above the base, follow the raw path
with single-successor calls only (deletion, successor, M). The run stops at
the base (the pattern then has a finite rank equal to the number of successor
calls, since no limit call occurred), at the first limit call, or at a cap.
Unlike i1_falsification_probe.py no Lean class is consulted: a finished run
is a complete finite computation of Qi's rank.

    python3 i1_small_census_deep.py ROWS [STEPS] [MAXLEN] [PROCS]

Output: counts by outcome, the longest finished runs, and every pattern that
meets a limit call or a cap (with the step count and shape at that point).
"""
import sys, collections, multiprocessing
from blp import *
from i1_small_census import patterns

def run(args):
    p0, cap, maxlen = args
    p = p0; n = 0; succ = 0; ml = 0; mw = 0
    while True:
        c = case(p)
        if c == 'zero': return ('done', n, succ, ml, mw, p0, None)
        if c == 'limit': return ('limit', n, succ, ml, mw, p0, p)
        L = length(p)
        if L > ml: ml = L
        w = len(p[0][-1])
        if w > mw: mw = w
        if c == 'M': p = M(p)
        else:
            if c == 'successor': succ += 1
            p = delete(p)
        n += 1
        if n >= cap: return ('steps', n, succ, ml, mw, p0, None)
        if length(p) > maxlen: return ('long', n, succ, ml, mw, p0, None)

def sh(p): return show((p[0][2:], p[1][2:]))

if __name__ == '__main__':
    k = int(sys.argv[1]); cap = int(sys.argv[2]) if len(sys.argv) > 2 else 200000
    maxlen = int(sys.argv[3]) if len(sys.argv) > 3 else 3000
    procs = int(sys.argv[4]) if len(sys.argv) > 4 else 12
    jobs = [(p, cap, maxlen) for p in patterns(k)]
    with multiprocessing.Pool(procs) as pool:
        res = pool.map(run, jobs, chunksize=8)
    tot = collections.Counter(r[0] for r in res)
    print('rows', k, 'patterns', len(res), dict(tot), 'caps', cap, maxlen)
    done = sorted((r for r in res if r[0] == 'done'), key=lambda r: -r[1])
    print('ranks of finished runs:', dict(collections.Counter(r[2] for r in done)))
    print('longest finished runs (steps, rank, max length, max last-row width):')
    for r in done[:12]: print(' ', r[1], r[2], r[3], r[4], '|', sh(r[5]))
    for kind in ('limit', 'steps', 'long'):
        rs = [r for r in res if r[0] == kind]
        print(kind, len(rs))
        for r in rs:
            print(' ', r[1], r[2], r[3], r[4], '|', sh(r[5]), ('=> ' + sh(r[6])) if r[6] else '')
