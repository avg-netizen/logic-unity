#!/usr/bin/env python3
"""period.py: scripts of words with periodic distances: letter number j (from 0) is j-c_j+1 (a leaf if this is 0), c periodic; tree size and shared size"""
import itertools, sys
from beam import *
res = []
def w(c, n, a=0): return [0] + [max(j - c[j % len(c)] + 1, 0) for j in range(1, n)]
for per in range(1, 5):
    for c in itertools.product(range(1, 9 if per < 4 else 7), repeat=per):
        a = [size[read(1, w(c, n))] for n in (12, 24)]
        res.append((a[1] / a[0], a, c))
    tab.clear(); del size[1:], kind[1:], base[1:]
res.sort(reverse=True)
seen = set()
for r, a, c in res[:12]:
    print(c, 'n = 8, 16, ..., 64: tree', [size[read(1, w(c, n))] for n in range(8, 65, 8)], 'shared', [dag(read(1, w(c, n))) for n in range(8, 65, 8)], w(c, 13))
