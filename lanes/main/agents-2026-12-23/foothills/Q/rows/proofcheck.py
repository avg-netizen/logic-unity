"""the steps of the proof in NOTE-6.md, section 3, kinds 0 and 1, on all rows X with at most SIZE points:
I  V(X) >= o(X), V(X) >= everything seen, V(X) is normal
II case leaf 1: V(X_n) strictly rising, below V(X); every normal g < V(X) in the list is <= some V(X_n)
III the values V(R) for calls of any row lie below V(X) and are cofinal in the normal rows of the list"""
import sys, bisect
from forests import forests, fstep
from rowrank import *
M, N = int(sys.argv[1]), int(sys.argv[2])
f = forests(M, 2); rows = [r for n in range(M + 1) for r in f(n)]
def G(r):
    for k, c in r:
        if k == 0: yield c
        else: yield from G(c)
def isnormal(r):
    return all(r[i] >= r[i + 1] for i in range(len(r) - 1)) and all(isnormal(c) if k == 0 else dec(c) for k, c in r) and all(e < r for e in G(r))
def dec(r): return all(r[i] >= r[i + 1] for i in range(len(r) - 1)) and all(isnormal(c) if k == 0 else dec(c) for k, c in r)
V = lambda r: norm(0, r)
o = lambda r: norm(1, r)
seenall = lambda r: max([seen(0, y)[0] for y in r if seen(0, y)], default=())
nl = sorted(r for r in rows if isnormal(r))
b = [0] * 6
for X in rows:
    v = V(X)
    b[0] += not isnormal(v); b[1] += v < o(X); b[2] += v < seenall(X)
    if isnormal(X): b[3] += v != X
    if not X: continue
    calls = [fstep(((0, X),), n) for n in range(N)]
    P = [tuple(V(c) for k, c in w) for w in calls]
    b[4] += any(p and p[0] >= v for p in P)
    i = bisect.bisect_left(nl, v)
    if i and not any(p and p[0] >= nl[i - 1] for p in P): b[5] += 1; b[5] < 4 and print(X, v, nl[i - 1])
print(f"{len(rows)} rows, {len(nl)} normal; failures: V not normal {b[0]}, V < o {b[1]}, V < seen {b[2]}, V changes a normal row {b[3]}, call not below {b[4]}, not cofinal {b[5]}")
