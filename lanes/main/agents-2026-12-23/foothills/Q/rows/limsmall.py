"""Lists of limits 0 and 1 only, any number of kinds.  The values are rows with ONE kind without limit (limits.rule([None])): the rule is also the map of the size.
E0(r) = value of a row r as contents of a point of kind 0.  one(k) = number of limits 1 among the kinds 1..k.
Terms: (0,x) countable; (1,()) = Omega; (1, c-1 times Omega, then v) = Omega^c * omega^v for a countable row v."""
from functools import lru_cache
from leandef_ops import add
import limits
g0 = limits.rule([None]).V
def rule(lim):
    assert all(x in (0, 1) for x in lim)
    m = [None] + list(lim); one = lambda k: sum(m[1:k + 1])
    W = (1, ())
    def power(c, v): return (1, (W,) * (c - 1) + v)              # Omega^c * omega^v, c >= 1
    def base(k):                                                 # Omega^(c+1) * (1+e): c limits 1 below k, e limits 0 after the last of them
        c = one(k - 1); e = 0
        for i in range(1, k): e = 0 if m[i] else e + 1
        return (power(c + 1, ()),) * (1 + e)
    @lru_cache(None)
    def E0(r):
        o = ()
        for k, Z in r:
            if k == 0: o += ((0, E0(Z)),)
            else:
                y = top(k, Z); o += ((1, y[1:] if y[0] == W else y),)    # omega^y = psi_1 of y without a first Omega
        return g0(0, o)
    @lru_cache(None)
    def top(k, Z):                                               # contents of a point of kind k >= 1 on the ground
        o = base(k)
        for i, (j, S) in enumerate(Z):
            if j == 0: o += ((0, E0(S)),); continue
            c = one(min(j, k))
            v = low(Z[:i], j, S) if m[j] and j <= k else E0(Z[:i + 1])
            if c: o += (power(c, v),)
            else: o = tuple(t for t in o if t[0]) + v            # the countable part anew
        return o
    @lru_cache(None)
    def low(P, j, S):                                            # contents of a point (j, S) one higher; P = what stands before it
        o = (); p = False
        for i, (l, U) in enumerate(S):
            p = p or one(min(l, j)) > 0
            if p: o = E0(P + ((j, S[:i + 1]),))
            elif l: o = E0(S[:i + 1])
            else: o = g0(0, o + ((0, E0(U)),))
        return o
    def key(r):
        o = ()
        for k, Z in r: o = add(o, (0, E0(Z)))
        return o
    key.E0 = E0; return key
