# Control for the lower bound of m2.py: along the all-zero walk from Z, no call shortens the tape
# by more than one row (checked on every step up to the bound), and Z[:9] is not passed.
import sys
from mw import *
B = stem + factorRows
Z = rawStep(B + [nodeRow(3, 9)], 0)
P = Z; n = 0; worst = 0; tgt = Z[:9]
while len(P) <= 200000:
    Q = rawStep(P, 0); n += 1
    worst = max(worst, len(P) - len(Q))
    assert is_prefix(tgt, Q) and Q != tgt
    P = Q
print('steps', n, 'rows', len(P), 'largest loss of rows in one call:', worst)
