#!/usr/bin/env python3
"""calls.py: calls of the parser D with and without a table; the lists it is called on"""
import sys, functools
from sizes import X, lenR, src, esz
import text
def run(U, table, cap=3000000):
    P0 = U[3:]; cnt = {'D': 0, 'St': 0, 'eq': 0}; seen = set()
    raw = text.D.__wrapped__
    class Cap(Exception): pass
    def D(m, k, P):
        cnt['D'] += 1
        if cnt['D'] > cap: raise Cap
        if table and (m, k, P) in memo: return memo[m, k, P]
        seen.add((k, P)); z = raw(m, k, P); memo[m, k, P] = z; return z
    memo = {}; old = text.D; text.D = D
    try: z = D(text.monus(len(U) - 3, 20), 0, P0)
    except Cap: z = 'cap'
    finally: text.D = old
    return z, cnt['D'], seen
def segs(U):
    P0 = U[3:]; return {text.unr(a, P0[a:b]) for a in range(len(P0) + 1) for b in range(a, len(P0) + 1)}
if __name__ == '__main__':
    s = 's'; m = lambda p, q, K=(), w=(): ('m', p, q, tuple(K), tuple(w))
    fam = {}
    p = s
    fam['left'] = [];  fam['right'] = []; fam['kid'] = []; fam['raise'] = []; fam['links'] = []; fam['kids'] = []
    a = b = c = s
    for i in range(1, 6):
        a = m(a, s); b = m(s, b); c = m(s, s, [c], [0]); r = s
        for _ in range(i): r = ('r', r)
        fam['left'].append(a); fam['right'].append(b); fam['kid'].append(c); 
        z = m(s, s)
        for _ in range(i): z = ('r', z)
        fam['raise'].append(z); fam['links'].append(m(s, s, [s], [0] + [1] * i)); fam['kids'].append(m(s, s, [s] * i, range(i)))
    for f, ps in fam.items():
        for i, p in enumerate(ps, 1):
            U = X.STEM + X.R(0, p); l = len(U) - 3
            z, n, seen = run(U, True)
            if l <= 70: z1, n1, _ = run(U, False)
            else: n1 = '-'
            S = segs(U)
            print(f, i, 'rows', l, 'source', src(p), 'read back', z == p or X.R(0, z) == U[3:] , 'calls with table', n, 'plain', n1, 'different (k, list)', len(seen), 'outside the segments', sum(P not in S for k, P in seen), flush=True)
