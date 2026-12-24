# Map from finite bad sequences of terms over c, g (1 place), f (3 places) to codes; test that it decreases.
# Name W: a tuple of monomials (l, factors), l places for terms, factors = tuple of names.  Term of T(W): () or (m, ys, ss), m index of a monomial.
import random, sys
from functools import lru_cache, cmp_to_key
sys.setrecursionlimit(100000)
W0 = ((1, ()), (3, ()))
C = ()
def g(x): return (0, (), (x,))
def f(x, y, z): return (1, (), (x, y, z))
@lru_cache(None)
def le(s, t):
    if s == (): return True
    if t == (): return False
    if any(le(s, x) for x in t[2]): return True
    return s[0] == t[0] and all(le(a, b) for a, b in zip(s[1], t[1])) and all(le(a, b) for a, b in zip(s[2], t[2]))
@lru_cache(None)
def quo(W, t):
    """Name of L(t) = {s in T(W): not t <= s}; None if t is the least term (L empty)."""
    if t == (): return None
    m, ys, ss = t; l, F = W[m]
    new = [W[i] for i in range(len(W)) if i != m]
    for j, y in enumerate(ys):
        q = quo(F[j], y)
        if q is not None: new.append((l, F[:j] + (q,) + F[j+1:]))
    for i, x in enumerate(ss):
        q = quo(W, x)
        if q is not None: new.append((l-1, F + (q,)))
    return tuple(new)
def pos(W, t, j=None, i=None):
    """index in quo(W,t) of the monomial for y-place j or x-place i"""
    m, ys, ss = t; l, F = W[m]; k = len(W)-1
    for a, y in enumerate(ys):
        if a == j: return k
        k += quo(F[a], y) is not None
    for a, x in enumerate(ss):
        if a == i: return k
        k += quo(W, x) is not None
@lru_cache(None)
def emb(W, t, s):
    """image in T(quo(W,t)) of s with not t <= s"""
    assert not le(t, s)
    if s == (): return ()
    m, ys, ss = t; n, zs, us = s
    if n != m: return (n - (n > m), zs, tuple(emb(W, t, u) for u in us))
    F = W[m][1]
    for j, y in enumerate(ys):
        if not le(y, zs[j]):
            return (pos(W, t, j=j), zs[:j] + (emb(F[j], y, zs[j]),) + zs[j+1:], tuple(emb(W, t, u) for u in us))
    for i, x in enumerate(ss):
        if not le(x, us[i]):
            return (pos(W, t, i=i), zs + (emb(W, x, us[i]),), tuple(emb(W, t, u) for k, u in enumerate(us) if k != i))
    assert 0
# codes: 0 seed; (n, p, q, s), s a decreasing tuple of codes (all exponents 0); val adds the seed to the last sum, so that no value is a fixed point
def lexs(a, b):
    for x, y in zip(a, b):
        c = cmp(x, y)
        if c: return c
    return (len(a) > len(b)) - (len(a) < len(b))
# the clauses S1, S2, S3, SE of RoadWeakBaseFinCmp (all exponents 0)
def sel(c, l, e, g): return l() if c < 0 else e() if c == 0 else g()
one = lambda: 1
def S3(u, x):
    if not u[3]: return -1
    return sel(cmp(u[3][0], x), lambda: -1, lambda: 0 if len(u[3]) == 1 else 1, one)
def S2(u, x): return sel(cmp(u[2], x), lambda: S3(u, x), lambda: 0 if not u[3] else 1, one)
def S1(u, x): return sel(cmp(u[1], x), lambda: S2(u, x), one, one)
@lru_cache(None)
def cmp(u, v):
    if u == 0: return 0 if v == 0 else -1
    if v == 0: return 1
    if u[0] < v[0]: return S1(u, v)
    if v[0] < u[0]: return -S1(v, u)
    return sel(cmp(u[1], v[1]), lambda: S2(u, v), lambda: sel(cmp(u[2], v[2]), lambda: S3(u, v), lambda: lexs(u[3], v[3]), lambda: -S3(v, u)), lambda: -S2(v, u))
desc = cmp_to_key(lambda a, b: -cmp(a, b))
def srt(xs): return tuple(sorted(xs, key=desc))
@lru_cache(None)
def lift(u): return 0 if u == 0 else (u[0]+1, lift(u[1]), lift(u[2]), tuple(map(lift, u[3])))   # raise: stages only grow along a branch
def printable(u, i=0): return u == 0 or (i <= u[0] and all(printable(x, u[0]) for x in (u[1], u[2]) + u[3]) and all(cmp(a, b) >= 0 for a, b in zip(u[3], u[3][1:])))
@lru_cache(None)
def val(W):
    A = [srt((0, 0, 0, srt(val(F) for F in fs)) for l, fs in W if l == k) for k in range(4)]
    G = lambda s: (0, 0, 0, s)
    d = srt(A[0] + (0,))
    return lift(G(d)) if A[3] else (0, G(A[2]), G(A[1]), d)
def dep(u): return 0 if u == 0 else max([u[0]] + [dep(x) for x in (u[1], u[2]) + u[3]])
def size(t): return 1 + sum(map(size, t[2])) if t else 1
def rnd(n):
    if n <= 1: return C
    if random.random() < .45: return g(rnd(n-1))
    k = n-1; a = random.randint(0, k-1); b = random.randint(0, k-1-a) if k-1-a > 0 else 0
    return f(rnd(a), rnd(b), rnd(k-a-b))
if __name__ == '__main__':
    random.seed(int(sys.argv[1])); N, S, mxl = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    steps = bad = pairs = badq = badv = 0; longest = big = deep = 0
    for _ in range(N):
        seq = []; W = W0; imgs = lambda t: t; hist = []
        for _ in range(60):
            t = rnd(random.randint(2, S))
            if any(le(a, t) for a in seq): continue
            u, V = t, W0
            for (V1, u1) in hist: u = emb(V1, u1, u)
            W2 = quo(W, u)
            if W2 is None: break
            steps += 1; big = max(big, len(W2))
            assert printable(val(W2)); deep = max(deep, dep(val(W2)))
            if W != W0 and cmp(val(W2), val(W)) >= 0: bad += 1; print('NOT DECREASING', len(seq)+1, t)
            # quasi-embedding on random terms outside the filters
            smp = [rnd(random.randint(1, S)) for _ in range(12)]; smp = [s for s in smp if not any(le(a, s) for a in seq + [t])]
            im = []
            for s in smp:
                x = s
                for (V1, u1) in hist + [(W, u)]: x = emb(V1, u1, x)
                im.append(x)
            for x, s in zip(im, smp):
                for y, r in zip(im, smp):
                    pairs += 1; badq += le(x, y) and not le(s, r)
            hist.append((W, u)); seq.append(t); W = W2
            if len(seq) >= mxl or len(W) > 4000: break
        longest = max(longest, len(seq))
    print(f'steps {steps}, not decreasing {bad}; pairs {pairs}, false embeddings {badq}; longest {longest}, most monomials {big}, highest stage {deep}')
