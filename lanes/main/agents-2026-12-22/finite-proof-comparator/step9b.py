"""Two side facts of the proof of (S2), and the padding reduction of section 3.
(BL)  base letters of read 3 u are within {0} for pure words u; base letters of read i a are below i for words scoped at i
(PAD) enc s embeds in enc t (Four.Emb)  =>  s embeds in t (ordered trees, branching <= 3, unlabelled:
      into a child, or children onto an increasing subsequence of children)
      enc leaf = atom 0; one child -> branch 0 (x, atom 1, atom 1); two -> branch 1 (x, y, atom 1); three -> branch 2 (x,y,z)"""
import itertools, port as P, port2 as Q
from functools import lru_cache
def baseletters(s):
    t = s[0]
    if t == 'nil': return set()
    if t == 'say': return {s[1]}
    if t == 'seq': return baseletters(s[1]) | baseletters(s[2])
    return baseletters(s[1])
bad = 0; n = 0
for L in range(0, 8):
    for u in itertools.product(*[[0] + list(range(3, 3 + j)) for j in range(L)]):
        n += 1; bad += not (baseletters(P.read(3, u)) <= {0})
print(f'(BL) pure words of length<=7: {n}; base letter other than 0 in {bad}')
bad = 0; n = 0
for i in (1, 2, 3):
    for L in range(0, 6):
        for a in itertools.product(*[range(i + j) for j in range(L)]):
            n += 1; bad += any(p >= i for p in baseletters(P.read(i, a)))
print(f'(BL) words scoped at i = 1,2,3 of length<=5: {n}; base letter >= i in {bad}')
# trees: tuples of children
def trees(N):
    T = {1: [()]}
    for n in range(2, N + 1):
        out = []
        for k in (1, 2, 3):
            for comp in itertools.product(range(1, n), repeat=k):
                if sum(comp) == n - 1:
                    for kids in itertools.product(*[T[c] for c in comp]): out.append(tuple(kids))
        T[n] = out
    return [t for n in sorted(T) for t in T[n]]
@lru_cache(maxsize=None)
def kemb(s, t):
    if any(kemb(s, c) for c in t): return True
    # children of s onto an increasing subsequence of children of t
    k, m = len(s), len(t)
    if k > m: return False
    if k == 0: return True
    for idx in itertools.combinations(range(m), k):
        if all(kemb(s[a], t[idx[a]]) for a in range(k)): return True
    return False
A0, A1 = ('a', 0), ('a', 1)
def enc(t):
    k = len(t)
    if k == 0: return A0
    c = [enc(x) for x in t] + [A1] * (3 - k)
    return ('b', k - 1, c[0], c[1], c[2])
TS = trees(7); bad = 0; n = 0; ne = 0; nk = 0
for s in TS:
    for t in TS:
        n += 1; e = Q.emb(enc(s), enc(t)); k = kemb(s, t)
        ne += e; nk += k
        if e and not k: bad += 1
print(f'(PAD) {len(TS)} ordered trees with <=7 nodes, branching <=3: {n} pairs; Four-embedded {ne}, Kruskal-embedded {nk}; Four-embedded but not Kruskal-embedded: {bad}')
