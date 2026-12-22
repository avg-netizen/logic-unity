# Child 0 of the omega-pointer tape over T1 = stem ++ [(0,1,3,4,5)/2] (body rank 4, no deletion,
# one non-shell row): follow the unary chain further.  Bound: wall time 150 s, tapes <= 60000 rows.
import sys, time
from tapes import *
T1 = stem + [((0,1,3,4,5),2)]
Q = base + T1[2:] + [nodeRow(3, len(T1) + 1)]
X = E(Q, 1)
print('child 0:', X)
t0 = time.time(); steps = 0; succ = 0; tally = {}
trace = []
while time.time() - t0 < 150 and len(X) <= 60000:
    c = case(X); tally[c] = tally.get(c, 0) + 1
    if steps < 14: trace.append((c, len(X), X[-1]))
    if c in ('zero', 'limit', 'del'): print('STOP at', c, 'after', steps, 'steps; rows', len(X), 'last row', X[-1]); break
    if c == 'successor': succ += 1
    X = rawStep(X, 0); steps += 1
    if steps % 400 == 0: print('steps', steps, 'rows', len(X), 'successors', succ, 'last row', X[-1][0][:3], '..', X[-1][0][-3:], '/', X[-1][1], 'len', len(X[-1][0]), flush=True)
print('end: steps', steps, 'rows', len(X), 'tally', tally)
for t in trace: print('  ', t)
