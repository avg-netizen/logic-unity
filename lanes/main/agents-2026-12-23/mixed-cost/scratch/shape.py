#!/usr/bin/env python3
"""shape.py SEED: rows (0,1,2,3,..) stand only in place 0 of R(k,p); labels of a tape with l rows below the stem are at most l+4, rows have at most 6 labels"""
import sys, random
from sizes import X
import canon
r = random.Random(int(sys.argv[-1])); bad = lab = wid = 0; mx = -99
for t in range(20000):
    p = canon.rnd(r.randrange(2, 16)); k = r.randrange(3); V = X.R(k, p)
    bad += any(row[0][:4] == (0, 1, 2, 3) for row in V[1:]); U = X.R(0, p)
    mx = max(mx, max(x for row in U for x in row[0]) - len(U)); wid = max(wid, max(len(row[0]) for row in U))
print('sources 20000: with a later row (0,1,2,3,..):', bad, '; largest label - l:', mx, '; longest row:', wid)
