"""Size of lists of 0 and none whose last limit is 1: values of limlast.py -> no limits, by the map of swallow.py (last kind read as "none").
python3 swallowlast.py LEN LIST BOUND   |   python3 swallowlast.py random LEN COUNT SEED LIST BOUND        BOUND = word without limits, e.g. 0,3,6,9
Checks: images strictly increasing; images normal; all below the value of BOUND."""
import sys, random
from rowrank import parse, word
from test_words import words
import limits, limlast
from swallow import maps
a = sys.argv[1:]; rnd = a[0] == "random"; a = a[rnd:]
lim = [None if x == "n" else int(x) for x in a[-2].split(",")]; J = len(lim) + 1
T, B = maps(lim[:-1] + [None]); g0 = limits.rule([None] * (B - 1)).V; g = lambda r: g0(0, r); f = limlast.rule(lim); rep = {}
if rnd:
    L, C, S = map(int, a[:3]); random.seed(S)
    for _ in range(C):
        w = [0]
        for _ in range(random.randint(2, L)):
            p = random.randrange(max(0, len(w) - 4), len(w)); v = w[p] + random.randint(1, J); i = len(w) - 1
            while w[i] >= v: i -= 1
            if v - w[i] <= J: w.append(v)
        rep.setdefault(f(parse(tuple(w))), tuple(w))
else:
    for w in words(int(a[0]), J): rep.setdefault(f(parse(w)), w)
top = g(parse(tuple(map(int, a[-1].split(","))))); v = sorted(rep); im = [T(x) for x in v]; n = [g(y) for y in im]
b = [i for i in range(1, len(v)) if not n[i - 1] < n[i]]; hi = [i for i in range(len(v)) if not n[i] < top]
for i in b[:3]: print("  not increasing", rep[v[i - 1]], rep[v[i]], word(im[i - 1]), word(im[i]))
for i in hi[:3]: print("  not below", rep[v[i]], word(n[i]))
print(a[-2], "->", B - 1, "kinds:", len(v), "ranks" + (" (random words)" if rnd else ""), "; not increasing", len(b), "; not normal", sum(x != y for x, y in zip(im, n)), "; not below", a[-1], ":", len(hi), "; greatest", *word(n[-1])[:14], flush=True)
