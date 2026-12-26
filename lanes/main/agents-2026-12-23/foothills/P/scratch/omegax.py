"""NOTE section 12: on omega^omega with sums and x -> omega*x, the conditions G, A, C single out
the rows with steps n. Points are lists of coefficients, lowest first."""
from itertools import product
def nf(x):
    x = list(x)
    while x and x[-1] == 0: x.pop()
    return tuple(x)
def add(x, y):
    if not y: return x
    k = len(y)-1
    return nf(y[:k] + ((x[k] if len(x) > k else 0) + y[k],) + x[k+1:])
def w(x, j=1): return (0,)*j + x if x else x
def lt(x, y):
    return (len(x), x[::-1]) < (len(y), y[::-1])
def times(x, n):
    r = ()
    for _ in range(n): r = add(r, x)
    return r
def tails(x):
    """all y with u + y = x for some u"""
    out = {()}
    for k, c in enumerate(x):
        for j in range(1, c+1): out.add(nf(x[:k] + (j,)))
    return out
def pw(l): return (0,)*l + (1,)
def cuts(s, sh, last, L):
    """all (q, r) with s = h + q + r, q + r = omega^sh * r + last; junk with coefficients <= 1"""
    T = tails(s); out = []
    for r in T:
        goal = add(w(r, sh), last)
        if goal not in T: continue
        l = len(goal)-1
        for junk in product(range(2), repeat=l):
            q = nf(junk + (1,))
            if add(q, r) == goal: out.append((q, r))
    return out
def test(L, cmax, steps):
    s = nf(sum(((0, 1) for _ in range(L+1)), ()))
    s1 = (1,)*(2*L+2)
    c2, c1 = cuts(s, 2, (0, 1), L), cuts(s1, 1, (1,), L)
    good = {n: [] for n in steps}; cnt = 0
    for x in product(range(cmax+1), repeat=2*L+2):
        if x[-1] == 0: continue
        cnt += 1
        T = tails(x)
        G = all(add(r, w(W)) == w(W) for q, r in c1 for W in T if add(q, W) in T)
        if not G: continue
        A = all(add(V, r) == add(r, r) for r in tails(s) if r for V in T if add(V, w(r)) == w(r) and add(r, w(V)) == w(V))
        if not A: continue
        for n in steps:
            ok = True
            for q, r in c2:
                R = add(q, r)
                for q2, r2 in c2:
                    if r2 != R: continue
                    Bs = [B for B in T if lt(B, q) and add(q, B) in T]
                    B2 = [B for B in T if lt(B, q2) and add(q2, B) in T]
                    if any(add(b2, w(R)) != add(w(b, 2), times(w(R), n+1)) for b in Bs for b2 in B2): ok = False
            if ok: good[n].append(x)
    for n in steps:
        want = [x for x in product(range(cmax+1), repeat=2*L+2)
                if all(x[2*i+1] == 1 and x[2*i] == x[0]+i*n and x[0] >= 1 for i in range(L+1))]
        print("L", L, "coefficients up to", cmax, "points", cnt, "step", n, "found", len(good[n]), "expected", len(want), "equal", good[n] == want)
def base(top, cmax):
    """solutions of t + s = omega^2 s + omega"""
    sols = set()
    for s in {nf(x) for x in product(range(cmax+1), repeat=top)}:
        g = add(w(s, 2), (0, 1))
        for t in {nf(x) for x in product(range(cmax+1), repeat=top+2)}:
            if add(t, s) == g: sols.add(g)
    return sorted(sols, key=len)
print("t + s = w^2 s + w:", base(4, 2))
test(1, 5, (0, 1, 2)); test(2, 4, (0, 1))
