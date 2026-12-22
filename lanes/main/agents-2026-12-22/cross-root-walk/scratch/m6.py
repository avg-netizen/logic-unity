# The witness that `lessTrial factorRows (pb 0)` scans for is the code of a plain walk from
# stem ++ pb 0 (15 rows) to stem ++ factorRows ++ [nodeRow 3 9].  Such a walk passes through the
# 14-row prefix of stem ++ pb 0 (`through`), and the all-zero walk is a shortest walk to a prefix
# (`zero_least`).  Bound: ROWS rows.
import sys, time
from mw import *
T = epsStep
P0 = stem + pb(T, 0)
assert len(P0) == 15 and P0 == family(T, 0)[:15]
tgt = P0[:14]
P = P0; n = 0; ROWS = 300000; t0 = time.time()
while True:
    if P == tgt: print('reached the 14-row prefix after', n, 'steps'); break
    P = rawStep(P, 0); n += 1
    assert is_prefix(tgt, P)
    if len(P) > ROWS:
        print('all-zero walk from stem ++ pb 0 to its 14-row prefix: after %d steps the tape has %d rows; more than %d steps; %.0fs' % (n, len(P), n + len(P) - 14, time.time() - t0)); break
