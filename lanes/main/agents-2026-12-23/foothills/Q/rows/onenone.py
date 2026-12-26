"""(1, none): kinds 0, 1 (limit 1), 2 (no limit) -> kinds 0, 1 without limit.
s reads the contents X of a point 2(X) in a point of kind 2; it also needs the row T before that point."""
import sys
from functools import lru_cache
from test_words import words
from totest import test
W = (1, ())
has = lambda r: any(k for k, _ in r)
def make(pend=True):
    @lru_cache(None)
    def o(r):
        if not r: return ()
        k, X = r[-1]
        return o(r[:-1]) + ((0, o(X)) if k == 0 else (1, t(1, X)),) if k < 2 else o(r[:-1]) + ((1, t(2, X)),)
    @lru_cache(None)
    def t(c, r):
        if not r: return () if c == 1 else ((1, (W,)),)
        k, X = r[-1]; q = t(c, r[:-1])
        if k == 0: return q + ((0, o(X)),)
        if k == 1 and not has(X): return q + ((1, o(X)),)
        if k == 2 and c == 2: return q + ((1, (W,) + s(r[:-1], X)),)
        return q + ((1, ((0, o(r)),)),)
    @lru_cache(None)
    def s(T, r):
        if not r: return ()
        k, X = r[-1]; q = s(T, r[:-1])
        if k == 1 or pend and k == 0 and r[-2:-1] and closed(r[:-1]): return q + ((0, o(T + ((2, r),))),)
        if k == 0: return q + ((0, o(X)),)
        return q + ((1, s(r[:-1], X)),)
    def closed(r):
        while r and r[-1][0] == 0: r = r[:-1]
        return bool(r) and r[-1][0] == 1
    return o
if __name__ == "__main__":
    for p in (True, False): test(make(p), [1, None], words(int(sys.argv[1]), 3), name=f"(1,n) pend={p}")
