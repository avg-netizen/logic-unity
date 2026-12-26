"""random longer words: does the map of swallow.py keep the order? python3 swpairs.py LEN COUNT SEED LIST"""
import sys, random
from rowrank import parse
from limits import rule
from swallow import maps
L, C, S = map(int, sys.argv[1:4]); lim = [None if x == "n" else int(x) for x in sys.argv[4].split(",")]
T, B = maps(lim); f0 = rule(lim).V; g0 = rule([None] * (B - 1)).V; J = len(lim) + 1; random.seed(S); W = []
for _ in range(C):
    w = [0]
    for _ in range(random.randint(2, L)):
        p = random.randrange(max(0, len(w) - 4), len(w)); v = w[p] + random.randint(1, J); i = len(w) - 1
        while w[i] >= v: i -= 1
        if v - w[i] <= J: w.append(v)
    x = f0(0, parse(tuple(w))); W.append((x, g0(0, T(x)), tuple(w)))
W.sort(); bad = [(a, b) for a, b in zip(W, W[1:]) if (a[0] < b[0]) != (a[1] < b[1]) or (a[0] == b[0]) != (a[1] == b[1])]
for a, b in bad[:2]: print("  bad", a[2], b[2])
print(lim, C, "random words, up to", L + 1, "letters; neighbours in the order that the map does not keep:", len(bad), flush=True)
