#!/usr/bin/env python3
"""reading2.py: second, independent test of the computation in finite-rest/NOTE.md, section 3, with the program finite-paper/scratch/text.py (written from the paper text):
all legal sources from a small grammar; do sources with the same rows R_0 have the same p<0>?  And: is print(p) a canonical code, read as a source with the value of p?"""
import sys, itertools, time
sys.argv = ['x', 'none']; sys.path.insert(0, '/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/finite-paper/scratch')
from text import *
def words(d, n):
    out = [()]; cur = [()]
    for k in range(n):
        cur = [w + (x,) for w in cur for x in range(d + k)]; out += cur
    return out
def level(prev, kids, nw):
    out = list(prev) + [('r', p) for p in prev]
    for p in prev:
        for q in kids:
            for d in range(3):
                for K in itertools.product(kids, repeat=d):
                    for w in words(d, nw): out.append(('m', p, q, K, w))
    return list(dict.fromkeys(out))
s0 = ['s', ('r', 's')]
s1 = level(s0, ['s'], 3)
s2 = level(s1, ['s', ('r', 's'), ('m', 's', 's', (), ())], 2)
S = [p for p in s2 if legal(p)]
t = {}
for p in S: t.setdefault(R(0, p), []).append(p)
big = [v for v in t.values() if len(v) > 1]
print('legal sources', len(S), 'tapes', len(t), 'tapes with several sources', len(big), 'pairs', sum(len(v) * (len(v) - 1) // 2 for v in big))
print('same rows, value not equivalent:', sum(cmp(at(v[0], 0), at(x, 0)) != 0 for v in big for x in v[1:]), '; not the same expression:', sum(at(v[0], 0) != at(x, 0) for v in big for x in v[1:]))
start = time.time(); n = bad = badv = 0
for p in sorted(S, key=lambda p: len(R(0, p))):
    if time.time() - start > 240: break
    U = prt(p); r = parse(U); n += 1
    if r is None or prt(r) != U: bad += 1
    elif cmp(at(r, 0), at(p, 0)) != 0: badv += 1
print('print(p) tested', n, 'not a canonical code', bad, 'other value', badv, 'largest tape', len(U))
