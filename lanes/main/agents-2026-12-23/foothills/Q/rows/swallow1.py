"""Size of 0 4 for the list (1, none): the values of limfirst.py go into one kind without limit (start 0 3), in the same order.
(0,x) -> (0,Tx), (1,x) -> (1,Tx), (2,z) -> (1, (1,()) + Tz).   python3 swallow1.py LEN | python3 swallow1.py random LEN COUNT SEED"""
import sys, random
from rowrank import parse
from leandef_ops import add
from test_words import words
import limits, limfirst
def T(r):
    o = ()
    for k, x in r:
        y = T(x)
        if k == 2:
            z = ((1, ()),)
            for c in y: z = add(z, c)
            y = z
        o = add(o, (min(k, 1), y))
    return o
f = limfirst.rule([1, None]); g0 = limits.rule([None]).V; g = lambda r: g0(0, r); rep = {}
if sys.argv[1] == "random":
    L, C, S = map(int, sys.argv[2:5]); random.seed(S)
    for _ in range(C):
        w = [0]
        for _ in range(random.randint(2, L)):
            p = random.randrange(max(0, len(w) - 4), len(w)); v = w[p] + random.randint(1, 3); i = len(w) - 1
            while w[i] >= v: i -= 1
            if v - w[i] <= 3: w.append(v)
        rep.setdefault(f(parse(tuple(w))), tuple(w))
else:
    for w in words(int(sys.argv[1]), 3): rep.setdefault(f(parse(w)), w)
v = sorted(rep); im = [T(x) for x in v]; n = [g(y) for y in im]
b = [i for i in range(1, len(v)) if not n[i - 1] < n[i]]; c = sum(x != y for x, y in zip(im, n))
for i in b[:4]: print("  not increasing", rep[v[i - 1]], rep[v[i]], im[i - 1], im[i])
print("(1, none) ->", len(v), "ranks; not increasing", len(b), "; images not values", c)
