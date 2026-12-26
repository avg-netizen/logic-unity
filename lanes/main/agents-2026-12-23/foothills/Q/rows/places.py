"""When has a row W' no greater rank than W in any place? python3 places.py SIZE_ROW SIZE_CONTEXT KINDS NI(0/1) behind(0/1)
A place: a forest with a hole for the whole contents of a point (behind = 1: other children may follow in the same row)."""
import sys
from forests import forests
from rowrank import *
M, CS, K, NI, BE = map(int, sys.argv[1:6])
f = forests(9, K)
def ni(r): return all(r[i][0] >= r[i + 1][0] for i in range(len(r) - 1)) and all(ni(c) for _, c in r)
ok = ni if NI else (lambda r: True)
rows = [r for n in range(M + 1) for r in f(n) if ok(r)]
def ctx(n, bottom=True):
    """contexts with n points around the hole, as functions; the hole lies in a point"""
    for a in range(n):
        for b in range(n - a):
            for S in f(a):
                for T in f(b):
                    if bottom and any(k for k, _ in S + T): continue
                    for k in ([0] if bottom else range(K)):
                        d = n - 1 - a - b
                        if d == 0:
                            yield lambda X, S=S, T=T, k=k: S + ((k, X),) + T
                            if BE and not bottom or BE:
                                for U in f(1): yield lambda X, S=S, T=T, k=k, U=U: S + ((k, X + U),) + T
                        else:
                            for g in ctx(d, False): yield lambda X, S=S, T=T, k=k, g=g: S + ((k, g(X)),) + T
C = [g for n in range(1, CS + 1) for g in ctx(n)]
val = {}
import bisect
for W in rows: val[W] = []
for g in C:
    vs = {}
    for W in rows:
        F = g(W); vs[W] = nf(F) if ok(F) else None
    o = {v: i for i, v in enumerate(sorted({v for v in vs.values() if v is not None}))}
    for W in rows: val[W].append(o[vs[W]] if vs[W] is not None else None)
def le(a, b): return all(x is None or y is None or x <= y for x, y in zip(val[a], val[b]))
def G(j, r):
    for k, c in r:
        if k >= j:
            if k == j: yield c
            yield from G(j, c)
def down(r): return all(r[i] >= r[i + 1] for i in range(len(r) - 1)) and all(down(c) for _, c in r)
def normal(r): return all(e < r for j in range(K) for e in G(j, r)) and all(normal(c) for _, c in r)
conds = {
 "A: W' < W and what W' holds in points of kind j is < W": lambda a, b: all(e < b for j in range(K) for e in G(j, a)),
 "B: ... or <= something that W holds in points of kind j": lambda a, b: all(e < b or any(e <= x for x in G(j, b)) for j in range(K) for e in G(j, a)),
 "C: only kinds 0": lambda a, b: all(e < b for e in G(0, a)),
 "A1: A, and no child in W', W smaller than the next one (hereditarily)": lambda a, b: down(a) and down(b) and all(e < b for j in range(K) for e in G(j, a)),
 "E: A1 with '< W itself' replaced by '< W' itself'": lambda a, b: down(a) and down(b) and all(e < a for j in range(K) for e in G(j, a)),
 "E1: E for kinds j and also inside all points of W'": lambda a, b: down(a) and down(b) and normal(a),
 "D: no condition": lambda a, b: True}
print(len(rows), "rows", len(C), "places")
for n, c in conds.items():
    t = bad = 0; ex = None
    for a in rows:
        for b in rows:
            if a < b and c(a, b):
                t += 1
                if not le(a, b):
                    bad += 1
                    if ex is None or len(str(a) + str(b)) < len(str(ex)) - 4: ex = (a, b)
    print(n, ":", t, "pairs,", bad, "greater somewhere", ex or "")

import itertools
nj = {W: [norm(j, W) for j in range(K)] for W in rows}
def F(a, b): return all(x <= y for x, y in zip(nj[a], nj[b]))
d1 = d2 = 0; e1 = e2 = None
for a in rows:
    for b in rows:
        p, q = F(a, b), le(a, b)
        if p and not q: d1 += 1; e1 = e1 or (a, b)
        if q and not p: d2 += 1; e2 = e2 or (a, b)
print("F: norm(j, W') <= norm(j, W) for all j  <=>  nowhere greater:", len(rows) ** 2, "pairs; only left", d1, e1 or "", "; only right", d2, e2 or "")
