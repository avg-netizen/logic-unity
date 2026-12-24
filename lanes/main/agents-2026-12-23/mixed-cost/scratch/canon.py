#!/usr/bin/env python3
"""canon.py: rows of R(0,p) against rows of R(0,canon p), and sizes, on random legal sources"""
import random, sys
from sizes import X, lenR, src, esz
r = random.Random(int(sys.argv[-1]))
def rnd(n):
    if n <= 1: return 's'
    x = r.random()
    if x < .2: return ('r', rnd(n - 1))
    d = r.choice([0, 1, 1, 2, 2, 3]); parts = [1] * (2 + d)
    for _ in range(max(n - 1 - 2 - d, 0)): parts[r.randrange(2 + d)] += 1
    ks = [rnd(a) for a in parts[2:]]
    if d and r.random() < .3: ks[-1] = ks[0]
    w = []
    for j in range(r.randrange(0, 8) if d else 0):
        w.append(r.randrange(d) if not w or r.random() < .4 else r.randrange(d + len(w)))
    return ('m', rnd(parts[0]), rnd(parts[1]), tuple(ks), tuple(w))
if __name__ == '__main__':
    N = 40000; longer = eq = same = e1 = e2 = 0; worst = 0
    for _ in range(N):
        p = rnd(r.randrange(2, 14)); assert X.legal(p)
        a, c = lenR(0, p), X.canon(p); b = lenR(0, c)
        longer += b > a; eq += b == a; same += c == p
        u = X.at(p, 0); e1 += esz(u) > a; e2 += src(p) > a and all(i in p[4] for i in range(len(p[3]))) if p[0] == 'm' else 0
    print('sources', N, 'canonical tape longer', longer, 'equal length', eq, 'already canonical', same, 'expression larger than rows', e1)
