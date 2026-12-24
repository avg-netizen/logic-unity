#!/usr/bin/env python3
"""grow.py: hill climbing for words whose script (function `read`) is large, as a tree and with equal parts shared"""
import random, sys
from sizes import X, ssize, dag, nl
def meas(w):
    s = X.read(1, w); q = set(); dag(s, q); return ssize(s), len(q)
r = random.Random(1); best = {}
pool = [((0,), 1)]
for n in range(2, 27):
    new = {}
    for w, _ in pool:
        for x in range(len(w) + 1): new[w + (x,)] = meas(w + (x,))[0]
    for w in list(new):
        for _ in range(3):
            v = list(w); i = r.randrange(len(v)); v[i] = r.randrange(i + 1); new[tuple(v)] = meas(tuple(v))[0]
    pool = sorted(new.items(), key=lambda t: -t[1])[:250]
    if n % 3 == 2: print(n, 'tree', pool[0][1], 'shared', meas(pool[0][0])[1], 'word of the value', nl(X.cnf(X.read(1, pool[0][0]))), pool[0][0], flush=True)
