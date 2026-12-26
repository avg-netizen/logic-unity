"""(limits 0 and 1 in any order, none), child by child -> kinds 0, 1 without limit.  u = last kind; c(i) = ones up to i; W = 1().
o as in translate3.py (K = 0), u included.  T u: the contents of a point of kind u in a point of smaller kind; a point u(X) in it: 1(W^c(u) two), where
two = p(X), or, if a point of a kind j with c(j) > 0 stands behind the last u of X: p0(X) 0(o(T u(X)))."""
import sys
from functools import lru_cache
from test_words import words
from totest import test
W = (1, ())
def tr(lim):
    u = len(lim); L = [None] + list(lim); assert L[u] is None and None not in L[1:u]
    c = lambda i: sum(x == 1 for x in L[1:i + 1])
    def base(k): return () if k <= 1 else (() if L[k - 1] else base(k - 1)) + ((1, (W,) * c(k - 1)),)
    flag = lambda j, X: any(l and c(min(l, j)) for l, _ in X)
    @lru_cache(None)
    def o(r):
        if not r: return ()
        j, X = r[-1]; return o(r[:-1]) + ((0, o(X)) if j == 0 else (1, T(j, X)),)
    @lru_cache(None)
    def N(w, r):
        if not r: return (W,) * w
        j, X = r[-1]; return N(w, r[:-1]) + ((0, o(X)),) if j == 0 else (W,) * w + ((0, o(r)),)
    @lru_cache(None)
    def T(k, r):
        if not r: return base(k)
        j, X = r[-1]; q = T(k, r[:-1])
        if j == 0: return q + ((0, o(X)),)
        if j == k == u: return q + ((1, (W,) * c(u) + two(r)),)
        e = c(min(j, k))
        if e and j <= k and L[j] == 1 and not flag(j, X): return q + ((1, N(e - 1, X)),)
        return q + ((0, o(r)) if e == 0 else (1, (W,) * (e - 1) + ((0, o(r)),)),)
    def tail(X):
        i = len(X)
        while i and X[i - 1][0] != u: i -= 1
        return X[:i], X[i:]
    def two(r):
        X = r[-1][1]; a, b = tail(X)
        return p(a) + ((0, o(r)),) if any(c(j) for j, _ in b) else p(X)
    @lru_cache(None)
    def p(r):
        if not r: return ()
        j, X = r[-1]; q = p(r[:-1])
        return q + ((0, o(X)) if j == 0 else (1, two(r)) if j == u else (0, o(r)),)
    return o
if __name__ == "__main__":
    lim = [None if x == "n" else int(x) for x in sys.argv[2].split(",")]; test(tr(lim), lim, words(int(sys.argv[1]), len(lim) + 1), show=3)
