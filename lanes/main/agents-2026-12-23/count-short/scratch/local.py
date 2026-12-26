"""local.py [seed seconds]: tests the two finite statements on which `count-short/NOTE.md`, section 3, rests.
A pattern D = (pts, gens, r2, good): x <1 l iff x good and [x] < l, or l <= t for a generator (x,t) with [x] < l. Old points are integers, new points Fractions > 10^6.
For a big old part N, a template Q on top and random tasks (rules D1, D2, U, V) and a random part D of N that contains the parameters used so far:
(L) D satisfies the laws;  (M) every task allowed over N is allowed over D, gives the same new points, and on the points of D and the new points the two results have the same relations;
(W) the stage satisfies the laws. Lists are tested up to length 2 (all) and 3 (random)."""
import sys, random, itertools
from fractions import Fraction as Fr
B = 10**6
class Pat:
    def __init__(s, pts, gens, r2, good): s.pts, s.gens, s.r2, s.good = set(pts), set(gens), set(r2), set(good)
    def R1(s, x, l): return x in s.pts and set(l) <= s.pts and (x,) < l and (x in s.good or any(g == x and l <= t for g, t in s.gens))
    def cp(s): return Pat(s.pts, s.gens, s.r2, s.good)
def lists(P, rng, k=40):
    p = sorted(P); o = [(a,) for a in p] + [(a, b) for a in p for b in p if b <= a]
    return o + [tuple(sorted(rng.choices(p, k=3), reverse=True)) for _ in range(k)] if p else []
def laws(S, rng):
    p = sorted(S.pts); L = lists(p, rng); r1 = {(x, l) for x in p for l in L if S.R1(x, l)}
    for x, y in S.r2:
        if not (x < y and S.R1(x, (y,))): return 's2/sub'
        if any((x, z) not in S.r2 for w, z in S.r2 if w == y): return 'tr2'
        if any(y2 > x and (x, y2) not in S.r2 for y2 in p if y2 < y and S.R1(y2, (y,))): return 'mix'
    for x in p:
        for y in p:
            if (x, (y,)) in r1 and any((x, l) not in r1 for l in L if (y, l) in r1): return 'tr1'
    return None
def res(N, P, T):
    """part of N on the points P, with the lists T (over P) as targets"""
    T = {t for t in T if set(t) <= P} | {(a,) for a in P}
    return Pat(P, {(x, t) for x in P if x not in N.good for t in T if N.R1(x, t)}, {(x, y) for x, y in N.r2 if x in P and y in P}, N.good & P)
def via(S, F, x, src): return any((x == y or (x, y) in S.r2) for y in F if y in src)
class Task:
    def __init__(s, **k): s.__dict__.update(k)
def allowed(S, h, t):
    if t.rule == 'D1': return S.R1(t.d, t.b) and all(t.d <= g and (g,) < t.b for g in t.G) and all(u < t.b for u in t.T) and all(x < t.d for x in t.F)
    if t.rule == 'D2': return (t.d, t.b) in S.r2 and all(t.d <= g < t.b for g in t.G) and all(x < t.d for x in t.F) and all(any((x == y or (x, y) in S.r2) and (y, g) in S.r2 for y in t.F)
        for x in S.pts if (x, t.d) in S.r2 for g in t.G if (x, g) in S.r2)
    if t.rule == 'U': return h[t.M] is not None and t.a in h[t.M] and (t.a, t.d) in S.r2 and all(g < t.a and all(z < g for z in S.pts if z < t.a and (z < B or z in h[t.M])) for g in t.G) and all((x < B or x in h[t.M]) and x < t.a for x in t.F)
    if t.rule == 'V': return t.a in S.good and (t.a, t.d) in S.r2 and all(g < t.a for g in t.G) and all(x < t.a and all(x < g for g in t.G) for x in t.F) and all((x, t.a) in S.r2 for x in t.F for g in t.G if (x, g) in S.r2)
def put(S, t):
    new = sorted(x for x in S.pts if x >= B); lo = max([x for x in new if x < t.d], default=t.d - 1); c = {x: x for x in t.F}; y = lo
    for g in sorted(t.G): y = (y + t.d) / 2; c[g] = y
    R = S.cp(); R.pts |= {c[g] for g in t.G}
    for g in t.G:
        for u in set(t.T) | {(q,) for q in t.G}:
            if S.R1(g, u): R.gens.add((c[g], tuple(c[x] for x in u)))
        if t.rule == 'D2' and S.R1(g, (t.b,)): R.gens |= {(c[g], (t.d,))} | {(c[g], u) for x, u in S.gens if x == t.d}
        for x in S.pts:
            if any((x == y or (x, y) in S.r2) and (y, g) in S.r2 for y in t.F): R.r2.add((x, c[g]))
        for q in t.G:
            if (g, q) in S.r2: R.r2.add((c[g], c[q]))
    return R
def rtask(S, h, rng):
    new = sorted(x for x in S.pts if x >= B); old = sorted(x for x in S.pts if x < B); r = rng.choice(('D1', 'D2', 'U', 'V')); d = rng.choice(new); M = a = b = None
    if r == 'D1':
        T = [u for x, u in S.gens if x == d]
        if not T: return None
        b = rng.choice(T); pool = [g for g in new if d <= g and (g,) < b]; dn = d
    elif r == 'D2':
        T = [y for x, y in S.r2 if x == d]
        if not T: return None
        b = rng.choice(T); pool = [g for g in new if d <= g < b]; dn = d
    elif r == 'U':
        A = [x for x, y in S.r2 if y == d and x >= B]
        if not A: return None
        a = rng.choice(A); Ms = [i for i, m in enumerate(h) if a in m]; M = rng.choice(Ms); pool = [g for g in new if g < a and all(z < g for z in h[M] if z < a)]; dn = a
    else:
        A = [x for x, y in S.r2 if y == d and x in S.good]
        if not A: return None
        a = rng.choice(A); pool = [g for g in old if g < a]; dn = a
    if not pool: return None
    G = set(rng.sample(pool, min(len(pool), rng.randint(1, 3)))); mn = min(G); F = [x for x in S.pts if x < dn and x < mn and (r != 'U' or x < B or x in h[M]) and (r != 'V' or x < B)]
    F = set(rng.sample(F, min(len(F), rng.randint(0, 5)))); p = sorted(F | G); T = {tuple(sorted(rng.choices(p, k=rng.randint(1, 3)), reverse=True)) for _ in range(4)}
    if r == 'D1': T = {u for u in T if u < b}
    return Task(rule=r, d=d, G=G, F=F, T=T, a=a, b=b, M=M)
def grow(k, n, rng, base):
    """a stage of C_k with n steps, renamed to integers from base on"""
    P = [Fr(B + 9 + i) for i in range(k)]; S = Pat(P, {(x, (y,)) for x in P for y in P if x < y}, {(x, y) for x in P for y in P if x < y}, ()); h = [set(P)]
    for _ in range(n * 30):
        if len(h) > n or len(S.pts) > 14: break
        t = rtask(S, h, rng)
        if t and allowed(S, h, t): S = put(S, t); h.append({x for x in S.pts if x >= B})
    nm = {x: base + i for i, x in enumerate(sorted(S.pts))}
    return Pat(nm.values(), {(nm[x], tuple(nm[y] for y in u)) for x, u in S.gens}, {(nm[x], nm[y]) for x, y in S.r2}, ())
def bigN(rng):
    N = Pat((), (), (), ()); b = 1
    for _ in range(rng.randint(1, 3)):
        S = grow(rng.randint(2, 3), rng.randint(1, 4), rng, b); b += len(S.pts) + 1
        N.pts |= S.pts; N.gens |= S.gens; N.r2 |= S.r2
        for x in S.pts:                       # goods before are <2 to nothing new here
            pass
        c = b; b += 1; N.r2 |= {(g, c) for g in N.good}; N.pts.add(c); N.good.add(c)
    return N
def top(N, rng):
    n = rng.randint(1, 3); w = [Fr(B + 9 + i) for i in range(n)]; gs = sorted(N.good); r2 = rng.random() < .7; s = rng.randint(0, len(gs)); S = N.cp(); S.pts |= set(w)
    for i, x in enumerate(w):
        S.r2 |= {(g, x) for g in gs[:s]}
        for y in w[i + 1:]: S.gens.add((x, (y,))); S.r2 |= {(x, y)} if r2 else set()
    if rng.random() < .5: S.gens |= {(x, (w[-1], rng.choice(sorted(S.pts)))) for x in w[:1]}
    # a generator given to the first point only is taken over by nothing else, as nothing new lies below it
    return S, gs[:s], w
def closed_top(S, w): return S
if __name__ == '__main__':
    import time
    sd, sec = (int(sys.argv[1]), float(sys.argv[2])) if len(sys.argv) > 2 else (1, 60); rng = random.Random(sd); t0 = time.time(); c = dict(N=0, steps=0, parts=0); rules = {}; bad = {}
    while time.time() - t0 < sec:
        N = bigN(rng); e = laws(N, rng); assert e is None, ('N', e)
        S, _, w = top(N, rng)
        if laws(S, rng): continue
        c['N'] += 1; h = [set(w)]; used = set(); usedT = set(); hist = []
        for _ in range(60):
            if len(S.pts) > 45 or len(hist) >= 7: break
            t = rtask(S, h, rng)
            if not t: continue
            oldpar = {x for x in set().union(t.F, t.G if t.rule == 'V' else (), {t.a} if t.rule == 'V' else (), *map(set, t.T)) if x < B}
            ok = allowed(S, h, t)
            if not ok:
                continue
            used |= oldpar; usedT |= {u for u in t.T if all(x < B for x in u)}
            S = put(S, t); h.append({x for x in S.pts if x >= B}); hist.append(t); rules[t.rule] = rules.get(t.rule, 0) + 1; c['steps'] += 1
        e = laws(S, rng)
        if e: bad['W ' + e] = bad.get('W ' + e, 0) + 1
        base = {x for x, y in S.r2 if y in w and x < B}          # sources of Q
        gen0 = {x for g, u in S.gens if g in w for x in u if x < B}
        for _ in range(3):
            P = used | base | gen0 | {x for x in N.pts if rng.random() < .4}; D = res(N, P, usedT | {u for u in lists(P, rng, 5) if rng.random() < .1}); c['parts'] += 1
            e = laws(D, rng)
            if e: bad['L ' + e] = bad.get('L ' + e, 0) + 1
            # start over D, then the same tasks
            S0 = Pat(set(D.pts) | set(w), D.gens | {(g, u) for g, u in S.gens if g in w}, D.r2 | {(x, y) for x, y in S.r2 if y in w}, D.good); hh = [set(w)]
            for t in hist:
                if not allowed(S0, hh, t): bad['M allowed ' + t.rule] = bad.get('M allowed ' + t.rule, 0) + 1; break
                S0 = put(S0, t); hh.append({x for x in S0.pts if x >= B})
            else:
                if hh != h: bad['M names'] = bad.get('M names', 0) + 1
                q = sorted(S0.pts)
                if {(x, y) for x, y in S.r2 if x in S0.pts and y in S0.pts} != S0.r2: bad['M r2'] = bad.get('M r2', 0) + 1
                for l in lists(q, rng):
                    for x in q:
                        if x >= B and S.R1(x, l) != S0.R1(x, l): bad['M r1'] = bad.get('M r1', 0) + 1
                        if x < B and S0.R1(x, l) and not S.R1(x, l): bad['M r1 old'] = bad.get('M r1 old', 0) + 1
    print('seed', sd, c, 'rules', rules, 'exceptions', bad)
