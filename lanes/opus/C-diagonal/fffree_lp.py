"""EXECUTED probe: do moment-balanced flows exist among binary words with no two consecutive
zero bits (no `ff`)?  Words of length n after the leading 1 (numbers in [2^n, 2^(n+1))).
Edge u -> v when v != u lies on the Collatz T-orbit of u (T n = n/2, (3n+1)/2), both in
range, both ff-free.  Balance: every monomial prod_{k in S} b_k with |S| <= D has equal
weighted sums at sources and targets.  LP: weights >= 0, sum = 1.  Float LP (scipy HiGHS);
a feasible answer is a lead, not a certificate (exact rational re-check needed)."""
import sys, itertools, numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

def T(m): return m // 2 if m % 2 == 0 else (3 * m + 1) // 2

def fffree(m, n):
    bits = [(m >> k) & 1 for k in range(n)]
    return all(not (bits[k] == 0 and bits[k + 1] == 0) for k in range(n - 1))

def run(n, D, maxedges=200000):
    lo, hi = 1 << n, 1 << (n + 1)
    words = [m for m in range(lo, hi) if fffree(m, n)]
    W = set(words)
    edges = []
    for u in words:
        x, seen = u, 0
        while x != 1 and seen < 10000:
            x = T(x); seen += 1
            if x in W and x != u:
                edges.append((u, x))
    mons = [S for k in range(D + 1) for S in itertools.combinations(range(n), k)]
    A = lil_matrix((len(mons) + 1, len(edges)))
    for j, (u, v) in enumerate(edges):
        for i, S in enumerate(mons):
            a = all((u >> k) & 1 for k in S); b = all((v >> k) & 1 for k in S)
            if a != b: A[i, j] = (1 if a else 0) - (1 if b else 0)
        A[len(mons), j] = 1
    b = np.zeros(len(mons) + 1); b[-1] = 1
    res = linprog(np.zeros(len(edges)), A_eq=A.tocsr(), b_eq=b, bounds=(0, None), method='highs')
    return len(words), len(edges), len(mons), res.status, (None if res.status else int((res.x > 1e-9).sum()))

if __name__ == '__main__':
    for n in map(int, sys.argv[1].split(',')):
        for D in map(int, sys.argv[2].split(',')):
            nw, ne, nm, st, supp = run(n, D)
            print(f'n={n} D={D} words={nw} edges={ne} monomials={nm} status={"FEASIBLE" if st==0 else st} support={supp}', flush=True)
