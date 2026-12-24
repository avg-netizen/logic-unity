#!/usr/bin/env python3
"""beam.py N WIDTH: large scripts read(1,w) for words w of length N over one leaf, by beam search from the last letter; trees with shared nodes, sizes counted as trees and with equal parts once"""
import sys
sys.setrecursionlimit(100000)
tab = {}; size = [1]; kind = [None]; base = [frozenset()]      # node 0 is the empty script
def mk(k):
    if k in tab: return tab[k]
    n = len(size); tab[k] = n; kind.append(k)
    if k[0] == 'say': size.append(1); base.append(frozenset([k[1]]))
    else: size.append(1 + size[k[1]] + size[k[2]]); base.append(base[k[1]] | base[k[2]] if k[0] == 'seq' else base[k[1]])
    return n
say = lambda p: mk(('say', p)); seq = lambda s, t: mk(('seq', s, t)); loop = lambda s, a: mk(('loop', s, a))
def sel(i, b, s, M):
    if s == 0: return 0
    if s in M: return M[s]
    k = kind[s]
    r = (s if (k[1] == i) == b else 0) if k[0] == 'say' else seq(sel(i, b, k[1], M), sel(i, b, k[2], M)) if k[0] == 'seq' else loop(sel(i, b, k[1], M), k[2])
    M[s] = r; return r
def process(i, x, t):
    if t == 0: return x
    k = kind[t]
    if k[0] == 'say': return loop(x, say(0)) if k[1] == i else seq(x, t)
    if k[0] == 'seq': return process(i, process(i, x, k[1]), k[2])
    s, a = k[1:]
    if not base[a]: return process(i, x, s)
    b, c = sel(i, True, s, {}), sel(i, False, s, {})
    return loop(seq(x, c), loop(b, a)) if base[b] else seq(x, loop(c, a))
def dag(s):
    S = set(); st = [s]
    while st:
        x = st.pop()
        if x in S: continue
        S.add(x)
        if x and kind[x][0] != 'say': st += kind[x][1:]
    return len(S)
def read(d, w):
    t = 0
    for j in range(len(w) - 1, -1, -1): t = process(d + j, say(w[j]), t)
    return t
if __name__ == '__main__':
    N, W = int(sys.argv[1]), int(sys.argv[2])
    for n in range(4, N + 1, 2):
        B = {0: ()}
        for i in range(n, 0, -1):
            C = {}
            for t, w in B.items():
                for p in range(i):
                    r = process(i, say(p), t)
                    if r not in C: C[r] = (p,) + w
            B = dict(sorted(C.items(), key=lambda x: (-size[x[0]] * (1 + len(base[x[0]])), x[1]))[:W])
        t = max(B, key=lambda t: size[t]); print('length', n, 'tree', size[t], 'shared', dag(t), 'word', *B[t], flush=True)
