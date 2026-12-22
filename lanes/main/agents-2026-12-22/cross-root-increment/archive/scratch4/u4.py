# The omega-pointer tape over T2 = stem ++ [(0,1,2,4,5)/2, (0,1,2,3,4,5,6)/3] (rank 3, no
# deletion, one non-shell row): ranks of its children by following the unary chain
# (successor / transient steps only).  Bound: STEPS unary steps per child, tapes <= ROWS rows.
import sys
from tapes import *
sys.setrecursionlimit(100000)
STEPS, ROWS = 400000, 4000
def unary_rank(P):
    X = P; succ = 0; steps = 0; longest = len(P)
    while steps < STEPS:
        c = case(X)
        if c == 'zero': return ('finite', succ, steps, longest)
        if c == 'limit': return ('reaches a limit case after', succ, steps, longest)
        if c == 'del': return ('reaches a deletion after', succ, steps, longest)
        if c == 'successor': succ += 1
        X = rawStep(X, 0)
        if X is None: return ('undefined', succ, steps, longest)
        longest = max(longest, len(X)); steps += 1
        if len(X) > ROWS: return ('tape too long', succ, steps, longest)
    return ('step bound', succ, steps, longest)
T2 = stem + [((0,1,2,4,5),2), ((0,1,2,3,4,5,6),3)]
T1 = stem + [((0,1,3,4,5),2)]
ctrl = stem + [nodeRow(0,4), nodeRow(0,5)]
print('control stem ++ two successor rows (rank 3):', unary_rank(ctrl))
for name, T in (('T1', T1), ('T2', T2)):
    print(name, 'rank:', unary_rank(T))
    Q = base + T[2:] + [nodeRow(3, len(T) + 1)]
    print('  omegaPointer case', case(Q))
    for m in range(4):
        C = E(Q, m + 1)
        print('  child', m, 'rows', len(C), ':', unary_rank(C), flush=True)
