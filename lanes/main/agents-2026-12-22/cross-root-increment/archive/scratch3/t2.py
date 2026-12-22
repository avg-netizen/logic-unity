# Limit tapes of 5 rows that do not start with the stem (third row not the leaf row), with last
# row nodeRow 4 5.  Stated bound: all 6 x 16 choices of rows 3 and 4; rank evaluator with a
# call budget; limits evaluated on children m = 0..3.
# Control: the stem tape base ++ [leaf, nodeRow 0 4, nodeRow 4 5] must come out as a limit of
# children ranks 3, 5, 9, 17 (rank omega: 1 + 1 + ... ).
import sys, itertools
from tapes import *
sys.setrecursionlimit(100000)

def step_ok(n, l):
    return (n % 2 == 1 and 2*l + 1 == n) or (n == 4 and l == 1) or (n > 4 and n % 2 == 0 and (2*l == n or 2*l + 2 == n))
def rows_at(i):
    out = []
    below = list(range(0, i))
    for k in range(1, len(below) + 1):
        for c in itertools.combinations(below, k):
            t = c + (i, i + 1)
            for l in range(1, len(t)):
                if step_ok(len(t), l): out.append((t, l))
    return out

BUDGET = [0]
def rank(P, depth=0):
    BUDGET[0] += 1
    if BUDGET[0] > 1500 or depth > 60: return "?"
    c = case(P)
    if c == 'zero': return 0
    if c == 'del': return rank(P[:-1], depth + 1)
    if c == 'successor':
        r = rank(P[:-1], depth + 1)
        return r + 1 if isinstance(r, int) else ('succ', r)
    if c == 'M':
        Q = M(P)
        return '?' if Q is None else rank(Q, depth + 1)
    kids = []
    for m in range(3):
        Q = E(P, m + 1)
        if Q is None: return 'undef'
        kids.append(rank(Q, depth + 1))
    return ('lim',) + tuple(kids)

leafrow = ((0,1,2,3,4),2)
ctrl = base + [leafrow, nodeRow(0,4), nodeRow(4,5)]
BUDGET[0] = 0
print('control', case(ctrl), rank(ctrl), flush=True)
def shell(r):
    t, l = r
    if all(x >= 3 for x in t): return True
    return t[:3] == (0,1,2) and all(x >= 3 for x in t[3:])
found = []
for r3 in rows_at(3):
    if r3 == leafrow: continue
    for r4 in rows_at(4):
        P = base + [r3, r4, nodeRow(4,5)]
        c = case(P)
        if c != 'limit': continue
        BUDGET[0] = 0
        rk = rank(P)
        # a sum inflate U D with U = base ++ [r3]: rows after must be lifted shells
        unl = (tuple(x - 1 if x >= 4 else x for x in r4[0]), r4[1])
        is_sum = shell(unl) and 3 not in r4[0]
        found.append((r3, r4, rk, is_sum))
print('limit tapes found:', len(found))
for r3, r4, rk, s in found:
    print(r3, r4, 'rank', rk, '| sum with U = base ++ [row 3]:', s)
