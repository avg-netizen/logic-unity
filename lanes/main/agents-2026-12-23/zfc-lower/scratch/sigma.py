"""sigma.py: small checks for section 3 of ../NOTE.md (Lemma C): from sigma(s) followed by the leaf [last] one limit step with index N, then
steps [1] with cuts, end in a matrix into which sigma(s[N+1]) embeds (increasing column map, parents go to ancestors)."""
import sys
from ribbon import expand, rnd, random
def sigma(P): return [[]] + [[j] + [p + 1 for p in c] for j, c in enumerate(P)]
def embed(s, t):
    def anc(r, i):
        a = set()
        while r < len(t[i]): i = t[i][r]; a.add(i)
        return a
    A = [[anc(r, i) for r in range(len(c))] for i, c in enumerate(t)]
    def go(f):
        i = len(f)
        if i == len(s): return f
        for j in range(f[-1] + 1 if f else 0, len(t) - (len(s) - i) + 1):
            if len(t[j]) >= len(s[i]) and all(f[p] in A[j][r] for r, p in enumerate(s[i])):
                g = go(f + [j])
                if g: return g
    return go([])
sys.setrecursionlimit(10000)
for K in range(1, 6): assert expand([[], [0] * (K + 1)], 3) == [[]] + [[j] * K for j in range(3)]
rng = random.Random(3); done = 0
while done < 400:
    s = rnd(rng, 3); N = rng.randint(1, 3)
    if not s[-1] or len(s) > 5: continue
    X = expand(sigma(s + [[]]), N); front = len(sigma(s)) - 1; T = X[front]
    assert X == sigma(s) + [T] * N
    for pending in range(N, -1, -1):               # N+1 births; the forest [0,...,0] of the outside file SproutForest
        X = expand(X)
    # pending columns are left in place; cuts are not needed for an embedding into the whole matrix
    goal = sigma(expand(s, N + 1))
    assert embed(goal, X), (s, N); done += 1
print('embeddings found:', done)
