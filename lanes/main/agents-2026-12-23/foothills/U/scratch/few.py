# Order alone, copying of at most n points at a time (relation <=_n). s(n): the least point above 0 that
# reaches everything is w^s(n). Ordinals below w^w: tuples of coefficients, highest exponent first, as dict-free tuples.
# rho[k]: how far a point with last exponent k reaches (offset). rho[k+1] = least last point of a forest with <= n-1
# points that does not occur in (0, rho[k]].
import sys
from functools import lru_cache
sys.setrecursionlimit(10000)
@lru_cache(None)
def forests(m):      # ordered forests with m points: tuples of trees, tree = forest of its children
    if m == 0: return ((),)
    return tuple((t,)+f for i in range(1, m+1) for t in forests(i-1) for f in forests(m-i))
def norm(z):         # z: tuple of (exponent, coefficient), exponents falling
    return z
def add(a, b):
    if not b: return a
    e = b[0][0]
    l = [p for p in a if p[0] > e]
    c = [p[1] for p in a if p[0] == e]
    return tuple(l) + ((e, b[0][1] + (c[0] if c else 0)),) + b[1:]
def up(z, k):        # least point > z divisible by w^k
    return add(z, ((k, 1),)) if k == 0 else add(tuple(p for p in z if p[0] >= k), ((k, 1),))
def run(n, show=False):
    F = [f for m in range(1, n) for f in forests(m)]
    rank = {(): 0}; rho = [()]
    while True:
        best = None; vals = {}
        for f in F:
            if f in rank or any(t not in rank for t in f): continue
            z = ()
            for t in f:
                z = up(z, rank[t]); z = add(z, rho[rank[t]])
            vals[f] = z
        if not vals: break
        b = min(vals.values()); rho.append(b)
        for f, z in vals.items():
            if z == b: rank[f] = len(rho) - 1
    if show:
        for k, z in enumerate(rho): print("   w^%d reaches +" % k, " + ".join("w^%d*%d" % p for p in z) or "0")
    return len(rho), len(F) == len(rank) - 1
for n in range(1, int(sys.argv[1]) + 1): print(n, *run(n, n == 4), flush=True)
