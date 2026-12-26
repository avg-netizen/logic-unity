"""UNFINISHED: lists (m, none) with finite m >= 1.  m = 1 is the rule of limfirst.py.  m = 2 fails: first 0 3 5 7 3 against 0 2 5 7 9 5 (6 letters).
m = 3: no failure up to 6 letters, which is too short to say anything (the same shape needs 7 or more)."""
from functools import lru_cache
from leandef_ops import add, later, put
NO = ((), False)
def rule(lim):
    m = lim[0]; assert m >= 1 and lim[1] is None
    def cut(path):
        c, r = path[-1]
        for c2, q in reversed(path[:-1]): r = q[:-1] + ((c, r),); c = c2
        return r
    def join(o, y):
        L = o[0][1] if o and o[0][0] == 1 and o[0][1] and o[0][1][0][0] == 2 else ()
        return ((1, add(L, y)),)
    def app(o, c, depth, drop=False):
        if depth == 0: return add(o[:-1] if drop else o, c)
        return put(o[:-1], (o[-1][0], app(o[-1][1], c, depth - 1, drop)), NO)
    E0 = lambda r: E(((0, r),))[0]
    @lru_cache(None)
    def E(path):
        """value; seen 0-contents; seen 1-contents; pending (p, f)"""
        c, r = path[-1]; d = len(path) - 1
        if not r: return (), NO, NO, None
        o, s, q, p = E(path[:-1] + ((c, r[:-1]),)); k, Z = r[-1]
        f = d - m
        shut = f >= 1 and k == 1 and (m == 1 or not Z)
        if shut and m == 1 or k == 0 and p and d == p[1] + 1 or f >= 1 and k == 2 and c == 1 and m == 1:
            h = p[1] if k == 0 else f
            x = E0(cut(path[h:])); i = p[0] if p and p[1] == h else 0
            return app(o, (0, x), i), later(s, (x, True)), later(q, NO), (i, h)
        if p and d > p[1]:
            o = app(o, (1, ()), p[0], True); s = later(s, (E0(cut(path[p[1]:])), True))
            if d == p[1] + 1 and k == 1 and not Z: return o, later(s, NO), later(q, NO), None
        if shut:
            x = E0(cut(path[f:])); return add(o, (0, x)), later(s, (x, True)), later(q, NO), (0, f)
        if k == 0:
            x = E0(Z); return put(o, (0, x), (x, True) if d == 0 and c == 0 else NO), later(s, (x, True)), later(q, NO), None
        if k == 2 and c == 0 and m > 1:
            x, z, _, _ = E(path[:-1] + ((1, r),)); return put(o, (1, x), z), later(s, z), NO, None
        if k == 2 and c == 0:
            x, z, _, _ = E(path + ((2, Z),)); y = (2, x)
            v = join(o, y); K, end = z
            if K >= v:
                v = K if end and len(K) == 1 and all(t >= y for t in K[0][1]) else join(K, y)
            return v, later(s, z), NO, None
        if k == 2 and c == 1 and d >= 1 and m == 1:
            x = E0(r); y = ((0, x),)
            for _ in range(m - d): y = ((1, y),)
            return put(o, (1, y), (y, True)), later(s, (x, True)), later(q, (y, True)), None
        x, z, y, e = E(path + ((k, Z),))
        if k == 1: y = (x, True)
        g = y if c == 1 else z if d == 0 else NO
        return put(o, (k, x), g), later(s, z), later(q, y), None if e is None else (e[0] + 1, e[1])
    def key(r):
        o = ()
        for k, Z in r: o = add(o, (0, E0(Z)))
        return o
    return key
