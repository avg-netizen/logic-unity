# Scaling of the navigator on position-led sources (coefficient level <= position level, so
# ht4 = 0 and im4 (mv p q) = img T (pb T (lv p)) (im p) (im q)).  Bound: 6 sources, fuel 5000 steps.
# Also a comparison by the two-cursor scan on walks with cuts (Python port of cscan).
import sys, time
from mw import *

T = epsStep
root = family(T, 0)
def lv(s): return 0 if s == 'seed' else lv(s[0]) + 1
def im(s): return factorRows if s == 'seed' else img(T, pb(T, lv(s[0])), im(s[0]), im(s[1]))
def show(s): return 'seed' if s == 'seed' else '(mv %s %s)' % (show(s[0]), show(s[1]))
s1 = ('seed', 'seed'); s2 = (s1, 'seed'); s3 = (s2, 'seed'); s3b = (s2, s2); s4 = (s3, 'seed'); s4b = (s3b, s3b)
walks = {}
for s in (s1, s2, s3, s3b, s4, s4b):
    U = stem + im(s)
    t0 = time.time()
    ms = navU(root, U, 5000)
    if ms is None: print(show(s), 'rows', len(U), ': no walk within fuel 5000'); continue
    P = root; mx = len(P)
    for st in ms:
        P = mstep(P, st); mx = max(mx, len(P))
    ok = case(P) == 'successor' and P[:-1] == U
    walks[s] = ms
    print('%s : level %d, tape %d rows, walk with cuts %d steps (%d calls), largest child index %d, longest tape %d rows, check %s, %.2fs'
          % (show(s), lv(s), len(U), len(ms), sum(1 for x in ms if x[0]=='c'), max(x[1] for x in ms if x[0]=='c'), mx, ok, time.time()-t0), flush=True)
def cstepD(P, s):
    R = mstep(P, s)
    return P if R is None else R
def cscan(k, P, Q, xs, ys):
    while True:
        if k == 0: return len(P) < len(Q)
        k -= 1
        if len(P) < len(Q):
            if not ys: return True
            Q = cstepD(Q, ys[0]); ys = ys[1:]
        elif len(Q) < len(P):
            if not xs: return False
            P = cstepD(P, xs[0]); xs = xs[1:]
        else:
            if not xs: return False
            if not ys: return True
            P = cstepD(P, xs[0]); Q = cstepD(Q, ys[0]); xs = xs[1:]; ys = ys[1:]
def lt(a, b): return cscan(len(a) + len(b), root, root, a, b)
order = [s for s in (s1, s2, s3, s3b, s4, s4b) if s in walks]
t0 = time.time()
print('comparison matrix (row < column):')
for a in order:
    print('  ', ' '.join('<' if lt(walks[a], walks[b]) else ('>' if lt(walks[b], walks[a]) else '=') for b in order), ' ', show(a))
print('%.2fs for %d comparisons' % (time.time() - t0, len(order)**2))
