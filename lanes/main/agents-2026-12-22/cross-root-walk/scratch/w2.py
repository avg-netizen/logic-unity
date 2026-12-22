# Length of the all-zero walk from root.take(k+1) down to the point where it NAMES root.take(k)
# (arrives at a successor tape Q with Q[:-1] == take k), for k = 8..15.  Bounds: STEPS, ROWS.
import sys, time
from tapes import *
T = epsStep
root = family(T,0)
STEPS, ROWS = int(sys.argv[1]), int(sys.argv[2])
for k in range(8, 16):
    P = root[:k+1]; tgt = root[:k]
    t0 = time.time(); n = 0; mx = len(P); res = None
    while True:
        c = case(P)
        if c == 'successor' and P[:-1] == tgt: res = 'named after %d steps' % n; break
        if P == tgt: res = 'PASSED THROUGH target itself at step %d (case %s)' % (n, c); break
        if not is_prefix(tgt, P): res = 'lost prefix at %d' % n; break
        if n >= STEPS: res = 'not finished in %d steps' % n; break
        P = rawStep(P, 0); n += 1
        if P is None: res = 'dead at %d' % n; break
        mx = max(mx, len(P))
        if len(P) > ROWS: res = 'tape > %d rows at step %d' % (ROWS, n); break
    print('take %d -> take %d: row %s case %s : %s ; longest tape %d ; %.1fs' % (k+1, k, root[k], case(root[:k+1]), res, mx, time.time()-t0), flush=True)
