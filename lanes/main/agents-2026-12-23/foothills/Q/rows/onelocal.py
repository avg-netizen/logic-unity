"""(1, none), child by child: readings o (contents of 0), t1 (of 1), t2 (of 2), p (of a 2 in a 2; closed leaves left out), flag q (a closed 1 after the last 2).
T 2(X) in contents of a 2:  1(W p(X)); but if q(X): 1(W p0(X) 0(o(T 2(X)))), p0(X) = p(X) up to the last 2.   No row outside is needed.
(Keeping the points of kind 0 behind the last 2 as well is wrong: 0 3 6 8 7 10 13.)"""
import sys
from functools import lru_cache
from test_words import words
from totest import test
W = (1, ())
has = lambda r: any(k for k, _ in r)
def q(r):
    for k, _ in reversed(r):
        if k: return k == 1
    return False
@lru_cache(None)
def o(r):
    if not r: return ()
    k, X = r[-1]; return o(r[:-1]) + ((0, o(X)) if k == 0 else (1, t(k, X)),)
def p0(r):
    while r and r[-1][0] < 2: r = r[:-1]
    return p(r)
def two(r): X = r[-1][1]; return p0(X) + ((0, o(r)),) if q(X) else p(X)
@lru_cache(None)
def t(c, r):
    if not r: return () if c == 1 else ((1, (W,)),)
    k, X = r[-1]; a = t(c, r[:-1])
    if k == 0: return a + ((0, o(X)),)
    if k == 1 and not has(X): return a + ((1, o(X)),)
    if k == 2 and c == 2: return a + ((1, (W,) + two(r)),)
    return a + ((1, ((0, o(r)),)),)
@lru_cache(None)
def p(r):
    if not r: return ()
    k, X = r[-1]; a = p(r[:-1])
    return a + ((0, o(X)),) if k == 0 else a if k == 1 else a + ((1, two(r)),)
if __name__ == "__main__":
    L = int(sys.argv[1]); test(o, [1, None], words(L, 3), name=f"(1,n) local, <= {L}")
    from onenone import make
    from rowrank import parse, nf
    f = make(); n = d = 0
    for w in words(L, 3): r = parse(w); n += 1; d += nf(f(r)) != nf(o(r))
    print("against onenone.py:", n, "words, differ", d)
