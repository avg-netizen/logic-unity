#!/usr/bin/env python3
"""sizes.py: sizes of source, expression, canonical source and canonical tape, against the rows of the given tape. Program text: finite-paper/scratch/text.py"""
import sys, os, itertools, random, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/../../finite-paper/scratch'); sys.dont_write_bytecode = True
import text as X
def ssize(s): return 1 if s is None or s[0] == 'say' else 1 + ssize(s[1]) + ssize(s[2])
def dag(s, seen):
    if s in seen: return
    seen.add(s)
    if s is not None and s[0] != 'say': dag(s[1], seen); dag(s[2], seen)
def nl(f): return 0 if f is None else f[1] * (1 + nl(f[0])) + nl(f[2])          # length of the word of powers
def lenR(k, p):                                                                    # number of rows of R(k,p)
    if p == 's': return 5
    if p[0] == 'r': return lenR(k + 1, p[1])
    P, Q, d = lenR(k, p[1]), lenR(k, p[2]), len(p[3]); L = P + Q + 6 * k + 6
    return P + L + sum(lenR(k, p[3][i]) + L if i < d else 1 for i in p[4])
def src(p): return 1 if p == 's' else 1 + src(p[1]) if p[0] == 'r' else 1 + src(p[1]) + src(p[2]) + sum(map(src, p[3])) + len(p[4])
def nsz(f): return 0 if f is None else 1 + nsz(f[0]) + nsz(f[2])
def esz(u): return 1 if u == 's' else 1 + esz(u[1]) + esz(u[2]) + sum((1 if o is None else esz(o)) + nsz(e) for o, e in u[3])
if __name__ == '__main__':
    if sys.argv[1] == 'words':
        # every word over d leaves: the sum against the letters. A leaf costs 100, an exponent its word of powers
        N = int(sys.argv[2])
        for d in (1, 2, 3):
            for perm in itertools.permutations(range(d)):
                # E[i]: values that increase or decrease; 's' < (0,s,s,()) < (0,(0..),s,())
                v = ['s', (0, 's', 's', ()), (1, 's', 's', ())]; E = [v[i] for i in perm]
                bad = tot = 0; mx = {}
                for n in range(1, N + 1 - (d - 1)):
                    for w in itertools.product(*[range(d + k) for k in range(n)]):
                        s = X.read(d, w); c = X.ssum(E, s); a = sum(x < d for x in w)
                        tot += 1; cost = 100 * len(c) + sum(nl(e) for o, e in c)
                        if cost > 100 * a + n - a: bad += 1; print('LONGER', d, perm, w, c) if bad < 4 else 0
                        z = ssize(s); q = set(); dag(s, q)
                        if z > mx.get(n, (0,))[0]: mx[n] = (z, len(q), w)
                print('leaves', d, 'order', perm, 'words', tot, 'canonical longer:', bad, 'largest script:', [(n, m[0], m[1]) for n, m in mx.items()]); last = mx
            print('   word of the largest script', last[max(last)])
