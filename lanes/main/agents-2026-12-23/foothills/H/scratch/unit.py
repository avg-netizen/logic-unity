"""Submonoids of the ordinals that contain a finite unit: the two maps of NOTE section 3, tested.
An ordinal below omega^K is the tuple of its coefficients, highest exponent first."""
import random
random.seed(2)
K = 6
def deg(x):
    for i, c in enumerate(x):
        if c: return K-1-i
    return -1
def add(x, y):
    d = deg(y)
    if d < 0: return x
    i = K-1-d
    return x[:i] + (x[i]+y[i],) + y[i+1:]
def times(x, n):
    r = (0,)*K
    for _ in range(n): r = add(r, x)
    return r
def coef(x, e): return x[K-1-e]
bad = tests = 0
for trial in range(1500):
    # finite set F, closed a little under addition, members of random degrees; 1 is a member
    degs = sorted(random.sample(range(1, K), random.randint(1, 4)))
    F = {(0,)*(K-1)+(1,)}
    for d in degs:
        for _ in range(2):
            F.add(tuple(0 if e > d else random.randint(1, 3) if e == d else random.choice((0, 0, 1, 2))
                        for e in range(K-1, -1, -1)))
    F = list(F); F += [add(random.choice(F), random.choice(F)) for _ in range(8)]
    # some near misses: neighbours in the order
    F = list(set(F)); D = sorted({deg(x) for x in F})
    N = 2*max(max(x) for x in F) + 1
    # (1) down: hidden exponents are written into the next visible exponent below
    def psi(x):
        out = [0]*K
        for d, nxt in zip(D, D[1:]+[K]):
            out[K-1-d] = sum(coef(x, h) * N**(h-d) for h in range(d, nxt))
        return tuple(out)
    P = {x: psi(x) for x in F}
    for x in F:
        for y in F:
            tests += 1
            if (x < y) != (P[x] < P[y]): bad += 1
            s, t = add(x, y), add(P[x], P[y])
            for z in F:
                if (s == z) != (t == P[z]): bad += 1
    # (2) up: the whole of omega^k goes into the submonoid
    T = {d: next(x for x in F if deg(x) == d) for d in D}
    k = len(D)
    def phi(c):  # c: coefficients for D, highest first
        r = (0,)*K
        for d, n in zip(reversed(D), c): r = add(r, times(T[d], n))
        return r
    def addk(a, b):
        for i in range(k):
            if b[i]: return a[:i]+(a[i]+b[i],)+b[i+1:]
        return a
    S = [tuple(random.randint(0, 2) for _ in range(k)) for _ in range(12)]
    for a in S:
        for b in S:
            tests += 1
            if (a < b) != (phi(a) < phi(b)): bad += 1
            if phi(addk(a, b)) != add(phi(a), phi(b)): bad += 1
print(tests, "pairs,", bad, "bad")
