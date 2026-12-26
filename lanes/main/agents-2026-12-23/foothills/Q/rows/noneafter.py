"""(0, none): kinds 0, 1 (limit 0), 2 (no limit) -> kinds 0, 1 without limit."""
import sys
from functools import lru_cache
from test_words import words
from totest import test
W = (1, ())
@lru_cache(None)
def o(r):
    if not r: return ()
    k, X = r[-1]
    return o(r[:-1]) + ((0, o(X)) if k == 0 else (1, t1(X)) if k == 1 else (1, t2(X)),)
@lru_cache(None)
def t1(r):
    if not r: return ()
    k, X = r[-1]; return t1(r[:-1]) + ((0, o(X)) if k == 0 else (0, o(r)),)
def t2(r): return (W,) + s(r)
@lru_cache(None)
def s(r):
    if not r: return ()
    k, X = r[-1]; return s(r[:-1]) + ((0, o(X)) if k == 0 else (0, o(r)) if k == 1 else (1, s(X)),)
if __name__ == "__main__":
    test(o, [0, None], words(int(sys.argv[1]), 3))
