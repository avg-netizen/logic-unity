"""Exact check of a dimension-3 example (from probe_isolate.py, rounded): upper triangular,
first entries 1, markers normalized, weakly orienting, state 2 of kind (B) (f=1, t=1=2=0,
0=3) live; isolating state 2 breaks weak orientation.  Prints all positive gaps."""
from common import *
F = Fr
def m(rows): return np.array([[F(x) for x in r] for r in rows], dtype=object)
M = {
 '0': m([[1,0,3,0],[0,0,0,3],[0,0,3,0],[0,0,0,1]]),
 '1': m([[1,0,0,0],[0,0,0,3],[0,0,0,0],[0,0,0,1]]),
 '2': m([[1,0,0,0],[0,0,0,3],[0,0,0,0],[0,0,0,1]]),
 'f': m([[1,0,0,0],[0,3,0,0],[0,0,1,0],[0,0,0,1]]),
 't': m([[1,0,0,0],[0,3,3,0],[0,0,0,0],[0,0,0,1]]),
 'L': m([[1,0,0,F(1)],[0,0,0,0],[0,0,0,0],[0,0,0,1]]),
 'R': m([[1,0,0,F(3,2)],[0,0,0,0],[0,0,0,3],[0,0,0,1]]),
}
G = gaps(M)
ok = all((g >= 0).all() for g in G.values())
print('weakly orients:', ok)
for nm, g in G.items():
    for a in range(4):
        for b in range(4):
            if g[a,b] != 0: print('  gap', nm, (a,b), g[a,b])
print('strict (0,3) gaps:', {nm: g[0,3] for nm, g in G.items()})
GI = gaps(isolate(M, 2))
for nm, g in GI.items():
    for a in range(4):
        for b in range(4):
            if g[a,b] < 0: print('  isolated breaks', nm, (a,b), g[a,b])
# trim the dead state 1 (unreachable: column 1 of every symbol is zero on row 0), then isolate 2
T = {}
for s in SY:
    A = M[s].copy(); A[1,:] = 0; A[:,1] = 0; T[s] = A
print('trimmed weakly orients:', all((g >= 0).all() for g in gaps(T).values()))
GT = gaps(isolate(T, 2))
print('trimmed+isolated weakly orients:', all((g >= 0).all() for g in GT.values()))
for nm, g in GT.items():
    for a in range(4):
        for b in range(4):
            if g[a,b] < 0: print('  breaks', nm, (a,b), g[a,b])
