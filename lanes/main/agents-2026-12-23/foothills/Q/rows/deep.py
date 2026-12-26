"""python3 deep.py PREFIX EXTRA COPIES LIST MODULE: all words PREFIX + at most EXTRA letters; steps go down, nothing of the family is left out"""
import sys, bisect, importlib
from rowrank import parse
from limits import call
P = tuple(map(int, sys.argv[1].split(","))); X, K = map(int, sys.argv[2:4]); lim = [None if x == "n" else int(x) for x in sys.argv[4].split(",")]
key = importlib.import_module(sys.argv[5]).rule(lim); J = len(lim) + 1
W = [P]; L = [P]
for _ in range(X):
    N = []
    for w in L:
        for v in range(1, w[-1] + J + 1):
            i = len(w) - 1
            while w[i] >= v: i -= 1
            if v - w[i] <= J: N.append(w + (v,))
    W += N; L = N
V = {w: key(parse(w)) for w in W}; vals = sorted(set(V.values())); rep = {}
for w in W: rep.setdefault(V[w], w)
a = b = 0
for w in W:
    x = V[w]; mx = ()
    for n in range(K + 1):
        y = key(parse(call(w, n, lim))); mx = max(mx, y)
        if not y < x: a += 1; (a < 4) and print("  not down", w, "->", call(w, n, lim)); break
    i = bisect.bisect_left(vals, x)
    if i and vals[i - 1] > mx: b += 1; (b < 4) and print("  left out", w, "below:", rep[vals[i - 1]])
print(lim, "beginning", P, "+", X, ":", len(W), "words,", len(vals), "ranks; not down", a, ", left out", b, flush=True)
