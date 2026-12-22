"""Walks with cuts (Python port of RoadCrossRootWalkCut).  A step is ('c', i): the call rawStep . i,
or ('k', k): cut to the first k rows (2 <= k < length).  nav(P, X) is the navigator: the walk
with cuts from P to X, chosen without search except for the child index at one limit call."""
from tapes import *

def copies(a, B, n):
    out = []
    for k in range(n):
        out += [mapRow(lambda x, d=len(B)*k: sh(a, d, x), r) for r in B]
    return out
def sequence(U, V, n): return U + copies(slot(U), V, n)
def closeAt(U, V): return U + V + [nodeRow(slot(U), slot(U + V))]
def pb(T, n): return sequence(factorRows, movePosition(T)(slot(factorRows)), n + 1)
def withReader(A, T):
    def f(j):
        a = attach(A, T)(j)
        return a + [readAt(j, j + len(T(j)), j + len(a))]
    return f
def seqB(T, V, n, k): return sequence(pb(T, n), withReader(atBlock(V), T)(slot(pb(T, n))), k)
def img(T, U, V, W): return U + inscribe(atBlock(V), W, T)(slot(U))
def succRow(P): return nodeRow(0, len(P) + 1)

def mstep(P, s):
    if s[0] == 'c': return rawStep(P, s[1])
    k = s[1]
    return list(P[:k]) if 2 <= k < len(P) else None
def mwalk(P, ms):
    for s in ms:
        P = mstep(P, s)
        if P is None: return None
    return P
def nameCut(root, ms):
    Q = mwalk(root, ms)
    if Q is None or case(Q) != 'successor': return None
    return Q[:-1]
def lcp(P, X):
    k = 0
    while k < len(P) and k < len(X) and P[k] == X[k]: k += 1
    return k
def proper_prefix(R, X): return len(R) < len(X) and X[:len(R)] == R
def nav(P, X, fuel=10000, trace=None):
    ms = []
    for _ in range(fuel):
        if trace is not None: trace.append(len(P))
        if P == X: return ms
        k = lcp(P, X)
        if k == len(X): s = ('k', k)
        elif k + 1 < len(P): s = ('k', k + 1)
        else:
            s = None
            for m in range(fuel):
                R = rawStep(P, m)
                if R is None: return None
                if not proper_prefix(R, X): s = ('c', m); break
            if s is None: return None
        P = mstep(P, s)
        if P is None: return None
        ms.append(s)
    return None
def fmt(ms): return '[' + ', '.join(('call %d' % s[1]) if s[0] == 'c' else ('cut %d' % s[1]) for s in ms) + ']'

# the Lean navigator `nav` (target = the child U)
def navU(P, U, fuel):
    ms = []
    f = fuel
    while True:
        if case(P) == 'successor' and P[:-1] == U: return ms
        if f == 0: return None
        k = lcp(P, U)
        if k + 1 < len(P): s = ('k', k + 1)
        else:
            s = None
            for m in range(f):
                R = rawStep(P, m)
                if R is not None and not is_prefix(R, U): s = ('c', m); break
            if s is None: return None
        P = mstep(P, s)
        if P is None: return None
        ms.append(s); f -= 1
