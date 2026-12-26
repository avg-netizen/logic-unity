"""List (1, none): kinds 0, 1 (limit 1), 2 (no limit).  path = ((c0, r0), (c1, r1), ...), c = kind of the point whose contents the row is (c0 = 0).
Kind 1 passes one point of kind 1 or 2: open at depth <= 1, closed on the row before at depth >= 2: (0, value of that row cut there)."""
from functools import lru_cache
from leandef_ops import add, later, put
NO = ((), False)
def rule(lim):
    assert lim == [1, None]
    def cut(path):
        c, r = path[-1]
        for c2, q in reversed(path[:-1]): r = q[:-1] + ((c, r),); c = c2
        return r
    def join(o, y):
        L = o[0][1] if o and o[0][0] == 1 and o[0][1] and o[0][1][0][0] == 2 else ()
        return ((1, add(L, y)),)
    E0 = lambda r: E(((0, r),))[0]
    @lru_cache(None)
    def E(path):
        """value of the last row; seen contents of kind 0; pending closed point at the end?; seen contents of kind 1"""
        c, r = path[-1]; d = len(path) - 1
        if not r: return (), NO, False, NO
        o, s, p, q = E(path[:-1] + ((c, r[:-1]),)); k, Z = r[-1]
        if d >= 2 and (k == 1 or k == 0 and p or k == 2 and c == 1):
            x = E0(cut(path[d - 1:])); return add(o, (0, x)), later(s, (x, True)), True, later(q, NO)
        if k == 0:
            x = E0(Z); return put(o, (0, x), (x, True) if d == 0 and c == 0 else NO), later(s, (x, True)), False, later(q, NO)
        if k == 2 and c == 0:                               # joins the row of kind 2 at the front of the value, its own or the seen one
            y = (2, E(path + ((2, Z),))[0])
            z = E(path + ((2, Z),))[1]
            v = join(o, y); K, end = z
            if K >= v:
                v = K if end and len(K) == 1 and all(t >= y for t in K[0][1]) else join(K, y)
            return v, later(s, z), False, NO
        if k == 2 and c == 1 and d >= 1:                    # d = 1: worth a point of kind 1 with the closed value of this row
            x = E0(r); y = ((0, x),); return put(o, (1, y), (y, True)), later(s, (x, True)), False, later(q, (y, True))
        x, z, _, y = E(path + ((k, Z),))
        if k == 1: y = (x, True)
        m = y if c == 1 else z if d == 0 else NO
        return put(o, (k, x), m), later(s, z), False, later(q, y)
    def key(r):
        o = ()
        for k, Z in r: o = add(o, (0, E0(Z)))
        return o
    return key
