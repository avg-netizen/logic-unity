"""Step B / L1 / L2 enumerations on Mixed diagrams and canonical codes, and the auxiliary lemmas of
the paper argument.  Mixed size as in stepA.py.  argv: B (size bound of legal Mixed terms)."""
import sys, itertools
import port as P, port2 as Q
from port import LT, EQ, GT
from stepA_gen import gen_mixed
B = int(sys.argv[1])
legal = gen_mixed(B, True)
print(f'legal Mixed terms of size<={B}: {len(legal)}', flush=True)

# (8) canonical: cmp (canonical p) p = eq ; canonical idempotent ; canonical legal
bad8 = 0; badidem = 0; badleg = 0
can = {}
for p in legal:
    c = Q.canonical(p); can[p] = c
    if Q.mcmp(c, p) != EQ:
        bad8 += 1
        if bad8 <= 3: print('COUNTEREXAMPLE (8):', p, c)
    if Q.canonical(c) != c: badidem += 1
    if not P.legal(c): badleg += 1
K = sorted(set(can.values()), key=repr)
print(f'(8) cmp (canonical p) p = eq: failures {bad8} of {len(legal)}; canonical not idempotent: {badidem}; canonical not legal: {badleg}')
print(f'canonical codes (distinct values of canonical on these terms): {len(K)}', flush=True)
# canonical_iff: cmp p q = eq  <->  canonical p = canonical q   (checked below with the matrix)

def total_preorder(X, cmp, name):
    N = len(X)
    M = [bytearray(N) for _ in range(N)]
    for i in range(N):
        for j in range(N): M[i][j] = cmp(X[i], X[j]) + 1
    skew = sum(1 for i in range(N) for j in range(N) if M[i][j] + M[j][i] != 2)
    L = [sum(1 for j in range(N) if M[j][i] == 0) for i in range(N)]
    bad = sum(1 for i in range(N) for j in range(N) if M[i][j] - 1 != (L[i] > L[j]) - (L[i] < L[j]))
    print(f'{name}: {N} elements, {N*N} pairs (= all {N**3} triples by the rank test): skew failures {skew}, transitivity failures {bad}', flush=True)
    return M

# L1 on canonical codes, and on all legal sources
MK = total_preorder(K, Q.mcmp, 'L1 (cmp on canonical codes)')
strict = sum(1 for i in range(len(K)) for j in range(len(K)) if i != j and MK[i][j] == 1)
print(f'   distinct canonical codes compared eq: {strict} (canonical_iff predicts 0)')
ML = total_preorder(legal, Q.mcmp, 'cmp on all legal Mixed sources')

# L2: Cover p q -> cmp q p != lt
def l2(X, name):
    cov = 0; bad = 0
    for p in X:
        for q in X:
            if Q.cover(p, q):
                cov += 1
                if Q.mcmp(q, p) == LT:
                    bad += 1
                    if bad <= 3: print('COUNTEREXAMPLE (L2):', p, q)
    print(f'{name}: {len(X)**2} ordered pairs, {cov} covered, of these with the reverse order (cmp q p = lt): {bad}', flush=True)
l2(K, 'L2 on canonical codes (Cover c c\' -> not before c\' c)')
l2(legal, 'L2 on all legal Mixed sources')
# canonical preserves the order (so L2 for sources transfers to codes)
bad = 0
for i, p in enumerate(legal[:400]):
    for q in legal[:400]:
        if Q.mcmp(can[p], can[q]) != Q.mcmp(p, q): bad += 1
print(f'cmp (canonical p) (canonical q) = cmp p q on the first {min(400,len(legal))}^2 pairs: failures {bad}')
# illegal sources
ill = [t for t in gen_mixed(B - 1, False) if not P.legal(t)]
l2(ill[:1500], f'L2 on illegal Mixed terms (first {min(1500,len(ill))} of {len(ill)} of size<={B-1}, letters up to one beyond scope)')
