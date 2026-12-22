"""Intermediate claims of the paper proof of Lemma A and of transitivity, raw expressions.
(D)  s1(u;x) = gt -> s1(x;u) = lt ;  s1(u;x) = eq -> s1(x;u) != gt        (u, x moves)
(M)  v <= w: s1(u;v) != gt -> s1(u;w) != gt ; s1(u;v) = lt -> s1(u;w) = lt (u move)
(K)  the key order KLe is total and transitive (n, then p, then q)
argv: W (pairs)  W3 (triples)"""
import sys
import port as P, stepC_gen as G
from port import LT, EQ, GT, O0, O1
W = int(sys.argv[1]); W3 = int(sys.argv[2])
def s3(u, x): return P.cmpCE(u[4], x)
def s2(u, x):
    r = P.cmpE(u[3], x)
    return GT if r == GT else (P.cnfIsNilOrd(u[4]) if r == EQ else s3(u, x))
def s1(u, x): return s2(u, x) if P.cmpE(u[2], x) == LT else GT
ex, _ = G.gen(W, 2, [O0, O1]); E = [u for w in sorted(ex) for u in ex[w] if u != 'S']
bad = 0; n = 0
for u in E:
    for x in E:
        s = s1(u, x); n += 1
        if s == GT and s1(x, u) != LT: bad += 1
        if s == EQ and s1(x, u) == GT: bad += 1
print(f'(D) {n} pairs of moves of weight<={W}: failures {bad}', flush=True)
ex, _ = G.gen(W3, 2, [O0, O1]); E3 = [u for w in sorted(ex) for u in ex[w]]
bad = 0; n = 0
for v in E3:
    for w in E3:
        if P.cmpE(v, w) == GT: continue
        for u in E3:
            if u == 'S': continue
            n += 1; a = s1(u, v); b = s1(u, w)
            if a != GT and b == GT: bad += 1
            if a == LT and b != LT: bad += 1
print(f'(M) {n} triples (u move, v <= w) of weight<={W3}: failures {bad}', flush=True)
def kle(u, v):
    if u[1] != v[1]: return u[1] < v[1]
    r = P.cmpE(u[2], v[2])
    if r != EQ: return r == LT
    return P.cmpE(u[3], v[3]) != GT
M3 = [u for u in E3 if u != 'S']
tot = sum(1 for u in M3 for v in M3 if not (kle(u, v) or kle(v, u)))
tr = sum(1 for u in M3 for v in M3 if kle(u, v) for w in M3 if kle(v, w) and not kle(u, w))
print(f'(K) key order on {len(M3)} moves: totality failures {tot}, transitivity failures {tr}')
