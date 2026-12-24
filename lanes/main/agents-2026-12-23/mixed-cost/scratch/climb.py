#!/usr/bin/env python3
"""climb.py SEED: hill climbing for large scripts of words over one leaf"""
import random, sys
from beam import *
r = random.Random(int(sys.argv[1]))
def val(w): return size[read(1, w)]
for n in (8, 11, 14, 17, 20, 23, 26):
    best = (0, None)
    for rs in range(12):
        w = [0] + [r.randrange(1 + j) for j in range(1, n)]; v = val(w); still = 0
        while still < 700:
            z = list(w)
            for _ in range(r.choice([1, 1, 2, 3])): j = r.randrange(1, n); z[j] = r.randrange(1 + j)
            u = val(z)
            if u >= v:
                still = 0 if u > v else still + 1; w, v = z, u
            else: still += 1
        best = max(best, (v, w)); tab.clear(); del size[1:], kind[1:], base[1:]
    print(n, best[0], 'shared', dag(read(1, best[1])), best[1], flush=True)
