# First-order types of the steps of the tower w, w^w, w^(w^w), ... with < and <=_1 (order 1, order alone).
# A type of depth m: atoms on the named points, and the set of types of depth m-1 after naming one more point (its name is m).
# Structures are built from points by: sum, sum of w copies, "one point that reaches all that follows".
# Limits of ordinals: the types along a fundamental sequence are taken as constant once CONST values in a row agree (not a proof).
import sys
from functools import lru_cache
sys.setrecursionlimit(1000000)
from ordn import *
CONST = 3
tab, inv = [], {}
def mk(m, at, ch):
    k = (m, at, ch)
    if k not in inv: inv[k] = len(tab); tab.append(k)
    return inv[k]
def srt(order, R): return (tuple(order), frozenset(R))
NOAT = srt((), ())
@lru_cache(None)
def empty(m): return mk(m, NOAT, frozenset())
@lru_cache(None)
def ren(t, a, b):
    m, (o, R), ch = tab[t]
    f = lambda x: b if x == a else x
    at = srt((tuple(sorted(map(f, g))) for g in o), ((f(x), f(y)) for x, y in R))
    return mk(m, at, frozenset(ren(c, a, b) for c in ch))
@lru_cache(None)
def low(t):
    m, at, ch = tab[t]
    if m == 1: return mk(0, at, frozenset())
    return mk(m-1, at, frozenset(ren(low(c), m, m-1) for c in ch))
@lru_cache(None)
def add(s, t):
    m, (o, R), ch = tab[s]; m2, (o2, R2), ch2 = tab[t]
    assert m == m2
    at = (o + o2, R | R2)
    if m == 0: return mk(0, at, frozenset())
    ls, lt = low(s), low(t)
    return mk(m, at, frozenset([add(c, lt) for c in ch] + [add(ls, c) for c in ch2]))
@lru_cache(None)
def om(t):
    m, at, ch = tab[t]
    if m == 0: return t
    l = low(t); P = [empty(m-1)]; 
    while True:
        q = add(P[-1], l)
        if q in P: break
        P.append(q)
    e = om(l)
    return mk(m, at, frozenset(add(p, add(c, e)) for p in P for c in ch))
@lru_cache(None)
def root(t, names=()):
    m, (o, R), ch = tab[t]
    at = ((names,) + o if names else o, R | frozenset((a, b) for a in names for g in o for b in g))
    if m == 0: return mk(0, at, frozenset())
    return mk(m, at, frozenset([root(low(t), tuple(sorted(names + (m,))))] + [root(c, names) for c in ch]))

def run(n):
    E = empty(n)
    def limprod(f):                    # product f(0) f(1) ... eventually constant
        L = []; i = 0
        while len(L) < CONST or len(set(L[-CONST:])) > 1:
            L.append(f(i)); i += 1
            if i > 40: raise RuntimeError("not constant: %s" % L)
        t = om(L[-1])
        for x in reversed(L[:-CONST]): t = add(x, t)
        return t
    @lru_cache(None)
    def J(x, y):                       # blocks w^a, x <= a < y, each w times: points from w^x to w^y
        if x >= y: return E
        if y[-1] == Z: return add(J(x, y[:-1]), om(b(y[:-1])))
        k = 0
        while fund(y, k) <= x: k += 1
        return limprod(lambda i: J(fund(y, k+i-1) if i else x, fund(y, k+i)))
    @lru_cache(None)
    def opn(e): return J(Z, e) if e else E          # points between 0 and w^e : w^0 = 1 up to w^e
    @lru_cache(None)
    def rooted(r, eta):                # first point reaches r, then all below eta (eta > 0)
        r1 = plus(r, ONE)
        if r1 >= eta: return root(seg0(eta))
        return add(root(seg0(r1)), seg(r1, eta))
    @lru_cache(None)
    def seg0(eta):                     # (0, eta)
        if not eta: return E
        t = opn(eta[0])
        return add(t, rooted(rho(eta[0]), eta[1:])) if eta[1:] else t
    @lru_cache(None)
    def seg(xi, eta):                  # [xi, eta), xi > 0
        if xi >= eta: return E
        i = 0
        while i < len(xi) and xi[i] == eta[i]: i += 1
        x, y = xi[i:], eta[i:]
        if not x: return rooted(rho(xi[-1]), y)
        f = x[0]; rest = x[1:]         # up to theta + w^f*2, then blocks up to w^(y0)
        t = seg(rest, (f,)) if rest else b(f)
        t = add(add(t, om(b(f))), J(plus(f, ONE), y[0]))
        return add(t, rooted(rho(y[0]), y[1:])) if y[1:] else t
    @lru_cache(None)
    def b(a): return rooted(rho(a), (a,))
    return b, opn, J, seg0
if __name__ == "__main__":
    n = int(sys.argv[1]); K = int(sys.argv[2])
    b, opn, J, seg0 = run(n)
    T = [ONE]                          # exponents of the tower: w^T
    ids = {}
    nm = lambda t: ids.setdefault(t, len(ids))
    for a in [nat(i) for i in range(1, 12)] + [W, plus(W, ONE), plus(W, W), W2, WW]:
        print("w^(%s): type %d, block %d" % (show(a), nm(opn(a)), nm(b(a))), flush=True)
    for k in range(K):
        T.append((T[-1],)); print("tower", k+2, "type", nm(opn(T[-1])), "block", nm(b(T[-1])), "types so far", len(tab), flush=True)
