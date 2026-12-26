"""One kind with limit m (None = no limit), kinds 0 and 1.  path = rows r0, r1, ..., each the contents of the last child (kind 1) of the one before.
Depth d <= m: points of kind 1 stay open.  Depth m+1: a point of kind 1 reaches only r1, so it counts as a point of kind 0 with the row r1 (cut there) as contents."""
from functools import lru_cache
from leandef_ops import add, later, put
NO = ((), False)
def rule(lim):
    m, = lim
    def cut(path):
        r = path[-1]
        for q in reversed(path[:-1]): r = q[:-1] + ((1, r),)
        return r
    @lru_cache(None)
    def closed(r, d):
        """does r, at depth d, hold a point of kind 1 at depth m+1?"""
        return any(k == 1 and (d == m + 1 or closed(Z, d + 1)) for k, Z in r)
    def lift(path, r, x):
        """the value of r with its last closed point raised to x, and nothing after it"""
        d = len(path)
        if d == m + 1: return ((0, x),)
        i = max(i for i, (k, Z) in enumerate(r) if k == 1 and closed(Z, d + 1))
        return put(E(path + (r[:i],))[0], (1, lift(path + (r[:i + 1],), r[i][1], x)), NO)
    @lru_cache(None)
    def E(path):
        """(value of the last row of path, greatest contents of kind 0 seen in it, first occurrence at the end?)"""
        r = path[-1]; d = len(path) - 1
        if not r: return (), NO
        o, s = E(path[:-1] + (r[:-1],)); k, Z = r[-1]
        if k == 0 and m is not None and d >= 2 and closed(r[:-1], d):
            x = E((cut(path[1:]),))[0]; return lift(path[:-1], r[:-1], x), later(s, (x, True))
        if k == 0:
            x = E((Z,))[0]; return put(o, (0, x), (x, True) if d == 0 else NO), later(s, (x, True))
        if m is not None and d == m + 1:
            x = E((cut(path[1:]),))[0]; return add(o, (0, x)), later(s, (x, True))
        x, z = E(path + (Z,))
        return put(o, (1, x), z if d == 0 else (x, True)), later(s, z)
    def key(r):
        o = ()
        for k, Z in r: o = add(o, (0, E((Z,))[0]))
        return o
    return key
