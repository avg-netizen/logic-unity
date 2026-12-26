# First-order types (depth n) of (0, w^a) with < and <=_1, for ALL a < epsilon_0, by the finite procedure of NOTE-4.md.
# M(a) = (0, w^a); A(a) = (0, rho(a)] = the reach of w^a moved to 0; beta(a) = M(a) . root(A(a)).
# A(w^h1 + .. + w^hm) = beta(h1) .. beta(hm).  M(c+1) = w copies of beta(c); M changes only at successors, finitely often (Steady.lean).
# N(h) = { type of A(x) : x < w^h } only grows.  `ev` is the list of all changes: (from a on, type of M(a), N(a)).
import sys
from steptypes import tab, empty, add, root, om, run
from ordn import *
class Dec:
    def __init__(s, n):
        s.n = n; s.ev = [(Z, empty(n), frozenset([empty(n)]))]; s.ac = {Z: empty(n)}; s.go()
    def state(s, h):
        return [e for e in s.ev if e[0] <= h][-1]
    def m(s, X): return X
    def beta(s, h): return add(s.m(s.state(h)[1]), root(s.alpha(h)))
    def alpha(s, x):
        if x not in s.ac: s.ac[x] = add(s.alpha(x[:-1]), s.beta(x[-1]))
        return s.ac[x]
    def least(s, Y, u, stack=()):      # least x >= u with alpha(x) in Y, if nothing changes after the last event
        if not Y or (Y, u) in stack: return None
        stack = stack + ((Y, u),)
        if u:
            b = s.beta(u[0]); Ns = s.state(plus(u[0], ONE))[2]
            x = s.least(frozenset(r for r in Ns if add(b, r) in Y), u[1:], stack)
            if x is not None and (not x or x[0] <= u[0]): return (u[0],) + x
            g0 = plus(u[0], ONE)
        else:
            if s.ac[Z] in Y: return Z
            g0 = Z
        for i, (e, X, Ns) in enumerate(s.ev):
            nx = s.ev[i+1][0] if i+1 < len(s.ev) else None
            if nx is not None and nx <= g0: continue
            lo = max(e, g0); mm = s.m(X); g = None
            Yg = frozenset(t for t in s.ev[-1][2] if any(add(add(mm, root(t)), r) in Y for r in Ns))
            c = s.least(Yg, lo, stack)
            if c is not None and (nx is None or c < nx[:-1]): g = c
            elif nx is not None and nx[:-1] >= g0:       # the point where the state changes
                b = s.beta(nx[:-1])
                if any(add(b, r) in Y for r in s.ev[i+1][2]): g = nx[:-1]
            if g is not None:
                b = s.beta(g); Nn = s.state(plus(g, ONE))[2]
                r = s.least(frozenset(r for r in Nn if add(b, r) in Y), Z, stack)
                return (g,) + r
        return None
    def go(s):
        while True:
            h, X, N = s.ev[-1]; m = s.m(X)
            def bad(t):
                b = add(m, root(t)); return om(b) != m or any(add(b, r) not in N for r in N)
            x = s.least(frozenset(t for t in N if bad(t)), h)
            if x is None: return
            b = s.beta(x); N2 = set(N); new = list(N)
            while new:
                r = add(b, new.pop())
                if r not in N2: N2.add(r); new.append(r)
            s.ev.append((plus(x, ONE), om(b), frozenset(N2)))
            print("change at a = %s: type of M: %d, |N| = %d" % (show(plus(x, ONE)), om(b), len(N2)), flush=True)
def interval(d, u, v):                 # { type of A(x) : u <= x < v }, only for exponents before the last change; recursion on v
    out = set()
    if u >= v: return out
    if not u: out.add(d.ac[Z]); u = None
    lv = v[0]
    if u is not None and u[0] == lv:     # same first exponent: cancel it
        b = d.beta(lv); return {add(b, t) for t in interval(d, u[1:], v[1:])}
    for t in interval(d, Z, v[1:]): out.add(add(d.beta(lv), t))
    if u is not None:                    # first exponent of u, then a rest from u[1:] up to w^(u0+1)
        for t in rests(d, u[1:], u[0]): out.add(add(d.beta(u[0]), t))
    lo = plus(u[0], ONE) if u is not None else Z
    cuts = [lo] + sorted(e[0] for e in d.ev if lo < e[0] < lv) + [lv]
    for p, q in zip(cuts, cuts[1:]):     # exponents g in [p, q): m is constant, N(g+1) is constant but for the last g
        if p >= q: continue
        e = d.state(p); m = d.m(e[1]); last = q[:-1] if q[-1] == Z else None
        body = interval(d, p, last) if last is not None else interval(d, p, q)
        out |= {add(add(m, root(t)), r) for t in body for r in e[2]}
        if last is not None: out |= {add(d.beta(last), r) for r in d.state(q)[2]}
    return out
def rests(d, u, c):                      # { type of A(x) : u <= x < w^(c+1) }
    if not u: return set(d.state(plus(c, ONE))[2])
    out = {add(d.beta(u[0]), t) for t in rests(d, u[1:], u[0])}
    if u[0] < c:
        g = plus(u[0], ONE); top = (c,)
        out |= interval(d, (g,), top) if g < c else set()
        out |= {add(d.beta(c), r) for r in d.state(plus(c, ONE))[2]}
    return out
def certificate(d):                      # NOTE-4.md, section 3: closed set Q without a bad type, so no later change
    a0, m, N = d.ev[-1]
    Q = set(interval(d, a0, (a0,))) if a0 < (a0,) else set(); new = list(Q)
    while new:
        b = add(m, root(new.pop()))
        for r in N:
            t = add(b, r)
            if t not in Q: Q.add(t); new.append(t)
    return len(Q), all(om(add(m, root(t))) == m and all(add(add(m, root(t)), r) in N for r in N) for t in Q)
if __name__ == "__main__":
    n = int(sys.argv[1]); d = Dec(n)
    print("depth", n, ": stable from a =", show(d.ev[-1][0]), " types used", len(tab))
    print("certificate: size, valid:", certificate(d), " changes", len(d.ev)-1)
    b, opn, J, seg0 = run(n); bad = k = 0
    for a in [nat(i) for i in range(0, 9)] + [W, plus(W, ONE), plus(W, nat(2)), plus(W, W), plus(plus(W, W), ONE), W2, plus(W2, ONE), plus(W2, W)]:
        k += 1; bad += opn(a) != d.m(d.state(a)[1]) or (a != Z and seg0(plus(rho(a), ONE)) != d.alpha(a))
    print("compared with direct summation:", k, "bad", bad)
