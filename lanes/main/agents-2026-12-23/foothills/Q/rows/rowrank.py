#!/usr/bin/env python3
"""Order of the ranks for all words of the copying system on one row (no bound on the reach). Definition of the system: RoadFootWords.
A row is a tuple of children (kind, row); Python's order of tuples is the order "child by child, kind first, then contents, beginning smaller".
nf(row): normal form. Same rank iff same normal form; greater rank iff greater normal form (tested by test.py)."""
from functools import lru_cache

def parse(w):
    """word (first letter 0) -> row of the ground"""
    def go(i, b):                      # children of a letter b-1, from place i on
        out = []
        while i < len(w) and w[i] >= b:
            k = w[i] - b
            c, i2 = go(i + 1, w[i] + 1)
            out.append((k, c)); i = i2
        return tuple(out), i
    r, i = go(0, 0); assert i == len(w); return r
def word(r, b=0):
    o = []
    for k, c in r: o.append(b + k); o += word(c, b + k + 1)
    return o

def call(w, n):
    """RoadFootWords.call with m = none"""
    w = list(w)
    a = w[-1]; w = w[:-1]
    if a == 0: return w
    def par(i, v):
        i -= 1
        while w[i] >= v: i -= 1
        return i
    p = par(len(w), a); j = a - w[p]; c = p
    if j > 1:
        while w[c] > 0:
            q = par(c, w[c])
            if w[c] - w[q] < j: break
            c = q
    t = w[c:]; d = a - 1 - w[c]
    return w[:c] + [x + d * i for i in range(n + 1) for x in t]

def absorb(r):
    out = []
    for x in r:
        while out and out[-1] < x: out.pop()
        out.append(x)
    return tuple(out)
def later(a, b):
    """a, b = (greatest contents, does its first occurrence stand at the very end) of two neighbouring parts, or None"""
    if a is None: return b
    if b is None or b[0] <= a[0]: return (a[0], False)
    return b
@lru_cache(None)
def seen(j, x):
    """greatest normal contents of a point of kind j in the child x, reached through points of kind >= j"""
    k, r = x
    if k < j: return None
    m = None
    for y in r: m = later(m, seen(j, y))
    return own(m, norm(j, r)) if k == j else m
def own(m, V): return (V, True) if m is None or V > m[0] else m
def put(V, e, m):
    """V, then the child e; m = what is seen in it"""
    X = absorb(V + (e,))
    if m is None or m[0] < X: return X
    Y, end = m
    return Y if end and Y[-1:] >= (e,) else absorb(Y + (e,))
@lru_cache(None)
def norm(j, r):
    """normal contents of a point of kind j with the row r (as given) as contents"""
    if not r: return ()
    x = r[-1]; k, c = x
    if k <= j + 1:
        m = seen(j, x)
        if k == j + 1: m = own(m, norm(k, c))
        return put(norm(j, r[:-1]), (k, norm(k, c)) , m)
    P = r
    R = norm(j + 1, P)                                  # first closed one level higher
    m = None
    for y in P: m = later(m, seen(j, y))
    if m is None or m[0] < R: return R
    Y, end = m; e = (j + 1, R)
    return Y if end and Y[-1:] >= (e,) else absorb(Y + (e,))
def nf(r): return absorb(tuple((k, norm(k, c)) for k, c in r))

if __name__ == "__main__":
    import sys
    def rd(s): return [int(x) for x in s.replace(",", " ").split()]
    A = [rd(s) for s in sys.argv[1:]]
    F = [nf(parse(w)) for w in A]
    for w, x in zip(A, F): print(*w, " normal form:", *word(x))
    if len(F) == 2: print("rank of the first is", "equal" if F[0] == F[1] else "smaller" if F[0] < F[1] else "greater")
