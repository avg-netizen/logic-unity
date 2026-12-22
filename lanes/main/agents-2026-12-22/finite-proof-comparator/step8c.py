"""Lemmas for (8b) and size bounds for the upper bound.
(S2)  scriptToCnf d K (read d (digit d k f)) = [(some K_k, f)]           (one printed term)
(S3)  read d (plus d w z) = app (read d w) (shift (read d z))             (w nonempty; script identity)
      app x nil = x; app x (say p) = seq x (say p); app x (seq s t) = app (app x s) t;
      app x (loop s a) = seq x (loop s a) if a live, app x s otherwise; shift adds |w| to letters >= d
(S4)  left fold of cnfAdd over the singletons of a chain-sorted sum returns the sum
(B1)  |read d w| <= 3*2^|w| - 2 (script nodes)        (B2) |shape p| <= 8^|p| (Four nodes, Mixed size)
"""
import sys, itertools
import port as P, port2 as Q, stepC_gen as G
from port import LT, EQ, GT, O0, O1
from stepA_gen import gen_mixed
# notations below eps0 by size: number of (exp,coeff) entries counted recursively, coefficients <= 2
def notations(N):
    by = {0: [()]}
    for n in range(1, N + 1):
        out = []
        for ne in range(0, n):           # size of leading exponent
            for e in by[ne]:
                for c in (1, 2):
                    for rest in by[n - 1 - ne]:
                        if not rest or P.ocmp(rest[0][0], e) == LT: out.append(((e, c),) + rest)
        by[n] = out
    return [x for n in sorted(by) for x in by[n]]
NOT = notations(int(sys.argv[1]))
ex, _ = G.gen(4, 2, [O0, O1]); pool = [u for w in sorted(ex) for u in ex[w]][:5]
bad = 0; n = 0
for f in NOT:
    for d in (1, 2, 3):
        for k in range(d):
            K = tuple(pool[(k + j) % len(pool)] for j in range(d))
            n += 1
            if P.scriptToCnf(d, K, P.read(d, Q.digit(d, k, f))) != ((K[k], f),): bad += 1
print(f'(S2) {len(NOT)} notations of size<={sys.argv[1]} (coefficients <= 2), d <= 3, every k < d: {n} instances; failures {bad}', flush=True)
def app(x, t):
    if t[0] == 'nil': return x
    if t[0] == 'say': return ('seq', x, t)
    if t[0] == 'seq': return app(app(x, t[1]), t[2])
    return ('seq', x, t) if P.live(t[2]) else app(x, t[1])
def shift(d, n, s):
    if s[0] == 'nil': return s
    if s[0] == 'say': return s if s[1] < d else ('say', s[1] + n)
    return (s[0], shift(d, n, s[1]), shift(d, n, s[2]))
def scoped_words(d, L): return itertools.product(*[range(d + k) for k in range(L)])
bad = 0; n = 0
for d in (1, 2):
    for Lw in (1, 2, 3, 4):
        for w in scoped_words(d, Lw):
            for Lz in (0, 1, 2, 3, 4):
                for z in scoped_words(d, Lz):
                    n += 1
                    if P.read(d, Q.plus(d, w, z)) != app(P.read(d, w), shift(d, len(w), P.read(d, z))): bad += 1
print(f'(S3) scoped words, d <= 2, |w| in 1..4, |z| <= 4: {n} instances; failures {bad}', flush=True)
def chain_ok(c):
    return all(P.cmpOptExp(c[i+1][0], c[i+1][1], c[i][0], c[i][1]) != GT for i in range(len(c)-1))
ex, cn = G.gen(7, 2, [O0, O1]); CS = [c for w in sorted(cn) for c in cn[w] if w <= 6]
bad = 0; n = 0; nu = 0; badu = 0
for c in CS:
    acc = ()
    for t in c: acc = P.cnfAdd(acc, (t,))
    if chain_ok(c):
        n += 1; bad += (acc != c)
    else:
        nu += 1; badu += (acc != c)
print(f'(S4) raw Cnf of cnfWt<=6: chain-sorted {n}, fold != sum in {bad}; unsorted {nu}, fold != sum in {badu}', flush=True)
def ssize(s): return 1 if s[0] in ('nil', 'say') else 1 + ssize(s[1]) + ssize(s[2])
bad = 0; n = 0; worst = 0
for d in (0, 1, 2):
    for L in range(0, 7):
        for w in scoped_words(d, L):
            n += 1; s = ssize(P.read(d, w)); worst = max(worst, s / (3 * 2 ** L - 2))
            if s > 3 * 2 ** L - 2: bad += 1
print(f'(B1) all scoped words with d <= 2, length <= 6: {n}; failures {bad}; largest ratio size/(3*2^|w|-2) = {worst:.3f}', flush=True)
def fsize(x): return 1 if x[0] == 'a' else 1 + fsize(x[2]) + fsize(x[3]) + fsize(x[4])
def msize(t):
    if t[0] == 'seed': return 1
    if t[0] == 'raise': return 1 + msize(t[1])
    return 1 + msize(t[1]) + msize(t[2]) + sum(msize(k) for k in t[4]) + len(t[5])
B = int(sys.argv[2])
for legal_only in (True, False):
    ts = gen_mixed(B if legal_only else B - 1, legal_only)
    bad = 0; worst = 0; wt_ = None
    for t in ts:
        a = fsize(Q.shape(t)); m = msize(t)
        if a > 8 ** m: bad += 1
        if a / m > worst: worst = a / m; wt_ = (a, m)
    print(f'(B2) {"legal" if legal_only else "all (letters up to one beyond scope)"} Mixed of size<={B if legal_only else B-1}: {len(ts)}; |shape| > 8^|p| in {bad}; largest |shape|/|p| = {wt_[0]}/{wt_[1]}', flush=True)
