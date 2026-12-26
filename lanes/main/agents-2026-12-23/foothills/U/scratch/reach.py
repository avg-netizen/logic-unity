# Order alone, all copying: least points for all forests with <= N points, below w^(w^w) .. ; exponents are ordinals.
# rho(a): how far theta + w^a reaches. Rule to test: rho(0) = 0, rho(a+1) = rho(a) + 1, rho(l) = L(sup rho(b), b < l),
# L(x) = x + rho(last exponent of x). Ordinals: tuples of exponents (weakly falling), exponents again such tuples.
from functools import lru_cache
Z = (); ONE = (Z,)
def le(a, b): return a <= b           # tuples of tuples: comparison is the order of normal forms
def add(a, b):
    if not b: return a
    return tuple(p for p in a if p >= b[0]) + b
def L(x): return add(x, rho(x[-1])) if x else x
@lru_cache(None)
def rho(a):                            # follow the normal form of a: sup over b < l of rho(b)
    if not a: return Z
    if a[-1] == Z: return add(rho(a[:-1]), ONE)
    return L(add(rho(a[:-1]), (a[-1],)))  # rho is x -> rho(theta) + (new part) behind theta; sup = rho(theta) + w^e
def show(a):
    if not a: return "0"
    s = []
    for e in a: s.append("1" if not e else "w" if e == ONE else "w^(%s)" % show(e))
    return "+".join(s)
@lru_cache(None)
def forests(m):
    if m == 0: return ((),)
    return tuple((t,)+f for i in range(1, m+1) for t in forests(i-1) for f in forests(m-i))
def least(F):                          # least last point of a covering of F, by ranks: rank = least a with rho(a) >= last point
    z = Z
    for t in F:
        k = rank(least(t))
        z = add(tuple(p for p in z if p >= k), (k,)); z = add(z, least(t))
    return z
@lru_cache(None)
def rank(z):                           # least a with rho(a) >= z
    if not z: return Z
    # search along normal forms: greedy
    a = Z
    while rho(a) < z:
        # largest e with sup of rho below a + w^e still <= z ; add w^e
        best = Z
        for e in cand(z):
            if add(rho(a), (e,)) <= z and e > best: best = e
        a = add(a, (best,))
    return a
def cand(z):
    out = {Z}
    for e in z: out.add(e)
    return out
if __name__ == "__main__":
    w = (ONE,)
    for a in [Z, ONE, ONE+ONE, w, w+ONE, w+w, (ONE+ONE,), (w,), (w,)+w, (w,)+w+ONE]:
        print("w^(%s) reaches +" % show(a), show(rho(a)))
    # check: x <=_1 y read from rho keeps closing, and every forest gets a value; exact copies are compared
    def reach(x): return L(x)
    def place(F, z, out):
        for t in F:
            k = rank(least(t)); z = add(tuple(p for p in z if p >= k), (k,)); x = z; i = len(out); out.append(x)
            z = place(t, z, out)
            assert z == add(x, least(t)), (F, show(z), show(x))
        return z
    n = bad = 0
    for m in range(1, 8):
        for F in forests(m):
            out = []; place(F, Z, out)
            par = []                    # relation of F on positions in the list
            def walk(G, up):
                for t in G:
                    i = len(par); par.append(set(up)); walk(t, up + [i])
            walk(F, [])
            for j in range(m):
                for i in range(j):
                    n += 1
                    if (i in par[j]) != (out[j] <= reach(out[i])): bad += 1; 
    print("pairs", n, "bad", bad)
    # the formula in print (Carlson; Wilken, arXiv 1710.01870, Prop. 1.1): lh(x) = x + lh(r1) + .. + lh(rm) for last exponent r1 + .. + rm
    def lh(x):
        r = x
        for p in (x[-1] if x else ()): r = add(r, lh((p,)))
        return r
    S = {Z}
    for _ in range(6):
        T = sorted(S)[:70]; S |= {add(a, (e,)) for a in T for e in T}
    print("printed formula, points", len(S), "equal", all(lh(x) == L(x) for x in S))
