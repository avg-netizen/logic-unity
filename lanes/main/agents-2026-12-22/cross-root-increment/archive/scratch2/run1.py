# Execution check: how long is the shortest walk that NAMES a tape at root 0, and how large is
# its path code?  nameChild T (n,c) = childAt (family T n) (pathOf c): a walk from the root to a
# tape Q of case "successor" with Q minus its last row equal to the target.
# Bounded BFS: child indices < IDX, depth <= DEPTH, at most NODES tapes, tapes of at most ROWS rows.
# Control: the search must find stem ++ pb epsStep 0 as an endpoint of the one-step walk [0].
import sys
from collections import deque
from tapes import *
sys.setrecursionlimit(100000)
IDX, DEPTH, NODES, ROWS = 3, 40, 60000, 400

def pair(a, b): return b*b + a if a < b else a*a + a + b
def number(xs):           # Mathlib: encode [] = 0, encode (a :: l) = succ (pair a (encode l))
    n = 0
    for a in reversed(xs): n = pair(a, n) + 1
    return n

T = epsStep
root = family(T, 0)
targets = {
    'stem++factorRows (= stem ++ im4 seed, rank C)': stem + factorRows,
    'stem++pb epsStep 0 (first self-position base)': stem + bRows(T, 0),
}
control = stem + bRows(T, 0) + movePosition(T)(slot(bRows(T, 0)))
key = lambda p: tuple(p)
seen = {key(root): []}
q = deque([root])
found = {}
ctrl = None
deep = 0
while q and len(seen) < NODES:
    P = q.popleft(); path = seen[key(P)]
    deep = max(deep, len(path))
    if P == control and ctrl is None: ctrl = path
    if case(P) == 'successor':
        for name, tg in targets.items():
            if name not in found and P[:-1] == tg: found[name] = path
    if len(path) >= DEPTH: continue
    for i in range(IDX):
        C = rawStep(P, i)
        if C is None or len(C) > ROWS: continue
        k = key(C)
        if k not in seen:
            seen[k] = path + [i]; q.append(C)
print('tapes visited', len(seen), 'bounds: idx <', IDX, 'depth <=', DEPTH, 'rows <=', ROWS)
print('deepest walk expanded', deep, '; queue left', len(q), '; shortest unexpanded walk', min((len(seen[key(x)]) for x in q), default=None))
print('control (stem ++ pb 0 ++ movePosition, one call):', ctrl)
for name in targets:
    if name in found:
        xs = found[name]; c = number(xs)
        print(name, '-> shortest walk found', xs, 'length', len(xs))
        print('   path code has', len(str(c)), 'decimal digits; search index pair(c,0) has', len(str(pair(c,0))), 'digits')
    else:
        print(name, '-> not found within the bounds')
for k in (4, 6, 8, 10, 12):
    print('code of the walk [0]*%d has %d decimal digits' % (k, len(str(number([0]*k)))))
