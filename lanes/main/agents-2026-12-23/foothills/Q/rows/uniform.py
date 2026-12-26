"""second form of the normal form, for the proof of all kinds: contents of a point of kind j have children of kind <= j + 1 only.
v(j, r y) = put(v(j, r), e, m): e = (k, v(k, Z)) for y = k(Z), k <= j + 1; e = (j + 1, v(j + 1, r y)) for k >= j + 2;
m = what is seen on level j in y: nothing (k < j), v(j, Z) at the end (k = j), s(j, Z) (k > j).   key = v(1, .)
python3 uniform.py LEN J: gives the same order as rowrank.nf on all words?"""
import sys
from functools import lru_cache
from rowrank import parse, nf, absorb
from leandef_ops import add, later, put
from test_words import words
@lru_cache(None)
def m(j, y):
    k, Z = y
    return ((), False) if k < j else (v(j, Z), True) if k == j else s(j, Z)
@lru_cache(None)
def s(j, r): return later(s(j, r[:-1]), m(j, r[-1])) if r else ((), False)
@lru_cache(None)
def v(j, r):
    if not r: return ()
    k, Z = r[-1]
    return put(v(j, r[:-1]), (k, v(k, Z)) if k <= j + 1 else (j + 1, v(j + 1, r)), m(j, r[-1]))
if __name__ == "__main__":
    L, J = map(int, sys.argv[1:3])
    p = {}
    n = 0
    for w in words(L, J):
        n += 1; r = parse(w); p.setdefault(nf(r), set()).add(v(1, r))
    ks = sorted(p); two = sum(len(p[x]) > 1 for x in ks); im = [min(p[x]) for x in ks]
    print(n, "words,", len(ks), "normal forms; two images:", two, "; order wrong:", sum(not a < b for a, b in zip(im, im[1:])))
