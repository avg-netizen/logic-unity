"""List (1, 1): kinds 0, 1, 2, both limits 1.  The values are rows with ONE kind without limit (limits.rule([None])), so the rule is also the map of the size.
E0(r) = value of a row r as contents of a point of kind 0; a row (0,x)... of such values stands for a countable number, (1,x) for a power of Omega."""
from functools import lru_cache
from leandef_ops import add
import limits
g0 = limits.rule([None]).V
O1 = (1, ())                                  # Omega
O2 = (1, (O1,))                               # Omega^2
def rule(lim):
    assert lim == [1, 1]
    @lru_cache(None)
    def E0(r):
        o = ()
        for k, Z in r: o += ((0, E0(Z)) if k == 0 else (1, top(k, Z)),)       # nothing absorbed here: g0 sees all of it
        return g0(0, o)
    @lru_cache(None)
    def top(k, Z):                            # contents of a point of kind k = 1, 2 on the ground: Omega^k + ..., the first Omega not written
        o = () if k == 1 else (O2,)
        for i, (j, S) in enumerate(Z):
            if j == 0: o += ((0, E0(S)),); continue
            v = low(Z[:i], j, S) if j <= k else ((0, E0(Z[:i + 1])),)
            o += ((1, v if min(j, k) == 1 else (O1,) + v),)
        return o
    @lru_cache(None)
    def low(P, j, S):                         # contents of a point (j, S) one higher; P = what stands before it
        o = (); p = False
        for i, (l, U) in enumerate(S):
            p = p or l > 0
            o += ((0, E0(P + ((j, S[:i + 1]),)) if p else E0(U)),)
        return o
    def key(r):
        o = ()
        for k, Z in r: o = add(o, (0, E0(Z)))
        return o
    return key
