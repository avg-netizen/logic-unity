"""the definitions of RoadFootRowOrder (dat, key) written out in Python, compared with rowrank.nf on all words with jumps <= 2"""
import sys
from rowrank import parse, nf, absorb
from test_words import words
def add(V, e): return absorb(V + (e,))
def later(a, b): return (a[0], False) if b[0] <= a[0] else b
def put(V, e, m):
    if m[0] < add(V, e): return add(V, e)
    return m[0] if m[1] and all(e <= c for c in m[0]) else add(m[0], e)
def dat(X):
    v0, v1, s = (), (), ((), False)
    for k, c in X:
        d = dat(c)
        e, m = ((0, d[0]), (d[0], True)) if k == 0 else ((1, d[1]), d[2])
        v0, v1, s = put(v0, e, m), add(v1, e), later(s, m)
    return v0, v1, s
n = bad = 0
for w in words(int(sys.argv[1]), 2):
    n += 1; bad += dat(parse(w))[1] != nf(parse(w))
print(n, "words, key differs from nf:", bad)
