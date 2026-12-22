# Stem tapes with a non-shell row: do they reach a deletion?
# Bound: all valid tapes stem ++ R with |R| <= RMAX rows; cone explored breadth-first with child
# indices < 2, at most NODES tapes of at most ROWS rows.  A tape is reported "no deletion found"
# only within these bounds.
# Controls: stem ++ factorRows (a root tape): no deletion; stem ++ [(0,4,5)/1]: deletion.
import sys, itertools
from collections import deque
from tapes import *
RMAX, NODES, ROWS = int(sys.argv[1]) if len(sys.argv) > 1 else 2, 300, 80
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
def shell(r):
    t, l = r
    if all(x >= 3 for x in t): return True
    if t[:3] != (0,1,2) or not all(x >= 3 for x in t[3:]): return False
    z = len(t) - 3
    return (z == 2 and l == 2) or (z == 3 and l == 3) or (l >= 3 and l + 2 <= z)
def finds_del(P):
    seen = {tuple(P)}; q = deque([P]); n = 0
    while q and n < NODES:
        X = q.popleft(); n += 1
        c = case(X)
        if c == 'del': return True
        if c == 'zero': continue
        for i in ((0, 1) if c == 'limit' else (0,)):
            Y = rawStep(X, i)
            if Y is None or len(Y) > ROWS: continue
            k = tuple(Y)
            if k not in seen: seen.add(k); q.append(Y)
    return False
print('control root tape:', finds_del(stem + factorRows), '(expected False); control junk:', finds_del(stem + [((0,4,5),1)]), '(expected True)', flush=True)
total = nonshell = clean = 0
examples = []
def rec(P, depth):
    global total, nonshell, clean
    if depth > 0:
        total += 1
        if not all(shell(r) for r in P[3:]):
            nonshell += 1
            if not finds_del(P):
                clean += 1
                if len(examples) < 12: examples.append(P[3:])
    if depth == RMAX: return
    for r in rows_at(len(P) + 1):
        rec(P + [r], depth + 1)
rec(list(stem), 0)
print('rows after the stem <=', RMAX, ': tapes', total, '; with a non-shell row', nonshell, '; of these, no deletion found', clean)
for e in examples: print('  ', e)
