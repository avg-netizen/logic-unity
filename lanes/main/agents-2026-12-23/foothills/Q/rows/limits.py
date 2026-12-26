"""Order of the ranks for words of the copying system WITH limits on the reach: limits 0 or none (None) for each kind 1, ..., n (kind = jump - 1).
u = the kinds without limit; they cut 0..n into blocks: 0..u1-1, u1..u2-1, ...; t(b) = last kind of block b.
Values of a row r y, y = k(Z):
  U(b)  contents of a point of kind t(b), if a next block exists:  kids <= u(b+1); sees contents of t(b)-points through kinds > t(b)
  V(b)  contents of the other points of block b (last block: of all):  kids <= t(b); a greater kid is closed: (t(b), U(b)(r y))
A local kind (the next kind has limit 0) sees its own direct contents V only."""
import sys
from functools import lru_cache
from rowrank import parse, absorb
from leandef_ops import add, later, put
NO = ((), False)
def rule(lim, top=None):
    """top: another value for open rows of the last block (limlast.py)"""
    n = len(lim); u = [0] + [i + 1 for i, x in enumerate(lim) if x is None]; B = len(u)
    t = [u[b + 1] - 1 if b + 1 < B else n for b in range(B)]
    bl = [max(b for b in range(B) if u[b] <= k) for k in range(n + 1)]
    single = lambda a: a + 1 < B and u[a] == t[a]        # a block of one kind, whose next kind has no limit
    def X(k, Z):
        """contents of a point of kind k"""
        b = bl[k]; return U(b, Z) if b + 1 < B and k == t[b] else V(b, Z)
    def split(o, a):
        return tuple(c for c in o if c[0] > t[a]), tuple(c for c in o if c[0] <= t[a])
    def own(a, T, k, x):
        """on level a: T, then a child of a kind of block a that is no collapse; it sees its own contents x"""
        return put(T, (k, x), (x, True))
    def fold(big, a, x, b):
        """points of kinds > t(a), then the part x of level a. U(b), a = b: points of kind t(b) are seen"""
        if b != a or not x or x[0][0] != t[a]: return big + x
        R = x[0][1]
        o = put(big, x[0], (R, True))
        if o == add(big, x[0]): return big + x
        for i, c in enumerate(x[1:]):
            g, T = split(o, a)
            o = g + (own(a, T, *c) if c[0] == u[a] and c[0] < t[a] else x[:i + 2])
        return o
    def local(o, a, r, b):
        """last child of a kind k in block a (not single), in a row of level U(b) or V: k = u(a) is added to the part of level a;
        k > u(a) (limit 0) refers to everything before it, so that part is computed anew"""
        k, Z = r[-1]
        g, T = split(o, a)
        if k == u[a] and k < t[a]: return fold(g, a, own(a, T, k, V(a, Z)), b)
        return fold(g, a, V(a, r), b)
    @lru_cache(None)
    def V(b, r):
        if not r: return ()
        if top and b == B - 1: return top(r)
        k, Z = r[-1]; a = bl[k]; o = V(b, r[:-1])
        if k > t[b]: return add(o, (t[b], U(b, r)))
        if single(a): return add(o, (k, U(a, Z)))
        if a < b: return local(o, a, r, None)
        if b + 1 < B and k == t[b]: return add(o, (k, U(b, Z)))
        return own(b, o, k, V(b, Z))
    @lru_cache(None)
    def U(b, r):
        if not r: return ()
        k, Z = r[-1]; c = u[b + 1]; a = bl[k]; o = U(b, r[:-1])
        if k <= t[b]:
            if not single(a): return local(o, a, r, b)
            return put(o, (k, U(a, Z)), (U(b, Z), True) if k == t[b] else NO)
        return put(o, (k, X(k, Z)) if k == c else (c, X(c, r)), sm(b, r[-1]))
    @lru_cache(None)
    def s(b, r): return later(s(b, r[:-1]), sm(b, r[-1])) if r else NO
    def sm(b, y):
        """greatest contents of points of kind t(b) seen in the child y through kinds > t(b), and whether its first occurrence is at the end"""
        k, Z = y
        if k > t[b]: return s(b, Z)
        if k == t[b]: return (U(b, Z), True)
        x = V(b, Z) if bl[k] == b else ()                # a local point that is worth at least a point of kind t(b)
        return (x[0][1], len(x) == 1) if x and x[0][0] == t[b] else NO
    def key(r):
        o = ()
        for k, Z in r: o = add(o, (0, X(0, Z)))
        return o
    key.V = V; key.U = U; key.X = X; key.low = lambda o, r: add(o, (r[-1][0], U(bl[r[-1][0]], r[-1][1]))) if single(bl[r[-1][0]]) else local(o, bl[r[-1][0]], r, None); key.with_top = lambda f: rule(lim, f)
    return key
def call(w, n, lim):
    """RoadFootWords.call with limits; lim[i-1] = limit of kind i"""
    a = w[-1]; w = list(w[:-1])
    if a == 0: return tuple(w)
    def par(i, v):
        i -= 1
        while w[i] >= v: i -= 1
        return i
    p = par(len(w), a); j = a - w[p]; c = p; left = 0 if j == 1 else lim[j - 2]
    while w[c] > 0 and left != 0:
        q = par(c, w[c])
        if w[c] - w[q] < j: break
        c = q; left = None if left is None else left - 1
    t = w[c:]; d = a - 1 - w[c]
    return tuple(w[:c] + [x + d * i for i in range(n + 1) for x in t])
