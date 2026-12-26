"""Lists none, ..., none (K times, K = 0 allowed), then limits 0 and 1 in any order.  Values: rows with K+1 kinds without limit; the rule is also the map of the size.
raw(r) = image of a row as contents of a point of kind <= K (not yet normal); num(r) = that row closed on level K, a row of kinds <= K ("a number below Omega_(K+1)").
one(k) = number of limits 1 among the kinds K+1..k; H = K+1; (H,()) = Omega; (H, c-1 times Omega, then v) = Omega^c * omega^v."""
from functools import lru_cache
import limits
def rule(lim):
    K = 0
    while K < len(lim) and lim[K] is None: K += 1
    n = len(lim); H = K + 1
    assert all(x in (0, 1) for x in lim[K:])
    m = [None] + list(lim); one = lambda k: sum(m[K + 1:k + 1])
    un = limits.rule([None] * (H if n > K else K)); W = (H, ())
    def power(c, v): return (H, (W,) * (c - 1) + v)
    def base(k):
        c = one(k - 1); e = 0
        for i in range(H, k): e = 0 if m[i] else e + 1
        return (power(c + 1, ()),) * (1 + e)
    @lru_cache(None)
    def raw(r):
        o = ()
        for k, Z in r:
            if k <= K: o += ((k, raw(Z)),)
            else: y = top(k, Z); o += ((H, y[1:] if y[0] == W else y),)
        return o
    @lru_cache(None)
    def num(r): return un.V(K, raw(r))
    @lru_cache(None)
    def top(k, Z):
        o = base(k)
        for i, (j, S) in enumerate(Z):
            if j <= K: o += ((j, raw(S)),); continue
            c = one(min(j, k)); v = low(Z[:i], j, S) if m[j] and j <= k else num(Z[:i + 1])
            o = o + (power(c, v),) if c else tuple(t for t in o if t[0] == H) + v
        return o
    @lru_cache(None)
    def low(P, j, S):
        o = (); p = False
        for i, (l, U) in enumerate(S):
            p = p or l > K and one(min(l, j)) > 0
            o = num(P + ((j, S[:i + 1]),)) if p else num(S[:i + 1]) if l > K else un.V(K, o + ((l, raw(U)),))
        return o
    key = lambda r: un(raw(r))
    key.raw = raw; key.un = un; return key
