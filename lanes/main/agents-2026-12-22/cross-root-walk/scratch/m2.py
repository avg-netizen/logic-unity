# (a) navigator on images of level-2 sources; (b) the plain all-zero walk from
# Z = stem ++ factorRows ++ [nodeRow 0 9] ++ (second copy of factorRows) down to its prefix of 9 rows
# (the last, forced, part of every plain walk that names the seed image).  Bound for (b): ROWS rows.
import sys, time
from mw import *
T = epsStep
root = family(T, 0)
def run(name, P):
    X = P + [succRow(P)]
    t0 = time.time(); tr = []
    ms = nav(root, X, trace=tr)
    if ms is None: print(name, ': navigator FAILED', flush=True); return
    ok = nameCut(root, ms) == P
    print('%s (%d rows): %d steps (%d calls, %d cuts), longest tape %d rows, nameCut = target: %s, %.2fs\n   %s'
          % (name, len(P), len(ms), sum(1 for s in ms if s[0]=='c'), sum(1 for s in ms if s[0]=='k'), max(tr), ok, time.time()-t0, fmt(ms)), flush=True)
im_seed = factorRows
im_m = img(T, pb(T, 0), factorRows, factorRows)                 # mv seed seed, level 1, ht 0
run('stem ++ im4 (mv (mv seed seed) seed)', stem + img(T, pb(T, 1), im_m, im_seed))
run('stem ++ im4 (mv (mv seed seed) (mv seed seed))', stem + img(T, pb(T, 1), im_m, im_m))
# (b)
ROWS = int(sys.argv[1])
B = stem + factorRows
n3 = B + [nodeRow(3, 9)]
Z = rawStep(n3, 0)
print('Z has', len(Z), 'rows; Z[:9] == seed ++ [nodeRow 0 9]:', Z[:9] == B + [nodeRow(0, 9)], '; case Z[:9]:', case(Z[:9]))
P = Z; n = 0; t0 = time.time(); tgt = Z[:9]
while True:
    if P == tgt: print('all-zero walk from Z reaches Z[:9] after', n, 'steps'); break
    P = rawStep(P, 0); n += 1
    if P is None: print('dead at', n); break
    if len(P) > ROWS:
        print('all-zero walk from Z: after %d steps the tape has %d rows (> %d); every step removes at most one row, so the walk has more than %d steps; %.0fs'
              % (n, len(P), ROWS, n + len(P) - 9, time.time() - t0)); break
