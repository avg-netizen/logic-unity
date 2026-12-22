"""Lemmas of the notation-level proof of (S2).  Scripts by size (nil, say 1; seq, loop 1+|s|+|t|).
sk = skeleton: exponents replaced by their notation `cnf`.
(REN)    f p = j+m <-> p = i+m on the letters of a   =>   sk (read j (a.map f)) = f applied to the base letters of sk (read i a)
(PROC)   all base letters of Z are i, scriptToCnf d K x = [(o,e)]  =>  scriptToCnf d K (process i x Z) = [(o, e + cnf Z)]
(PROC-N) all base letters of Z are i  =>  cnf (process i x Z) = cnf x * w^(cnf Z)
(APP-N)  cnf (app x Z) = cnf x + cnf Z
(RAISE)  cnf (read 3 (0 :: rise 4 u)) = w^(cnf (read 3 u))          u a pure word (letters 0 or pointers, scoped at 3)
(JOIN)   cnf (read 3 (join u v)) = cnf (read 3 u) + cnf (read 3 v)   u, v pure words
(PW)     cnf (read 3 (powerWord f)) = f ; powerWord f is a pure word
(NOT)    identities of notations used: a+0=a, 0+a=a, (a+b)+c=a+(b+c), a*w^0=a, 0*w^c=0, (a*w^b)*w^c=a*w^(b+c), 1*w^g=w^g
argv: BS (script size)  LW (word length)  NN (notation size)"""
import sys, itertools
import port as P, port2 as Q, stepC_gen as G
from port import O0, O1, LT, EQ, GT
BS = int(sys.argv[1]); LW = int(sys.argv[2]); NN = int(sys.argv[3])
def sk(s):
    t = s[0]
    if t in ('nil', 'say'): return s
    if t == 'seq': return ('seq', sk(s[1]), sk(s[2]))
    return ('loop', sk(s[1]), P.cnf(s[2]))
def mapbase(f, s):
    t = s[0]
    if t == 'nil': return s
    if t == 'say': return ('say', f(s[1]))
    if t == 'seq': return ('seq', mapbase(f, s[1]), mapbase(f, s[2]))
    return ('loop', mapbase(f, s[1]), s[2])
def baseletters(s):
    t = s[0]
    if t == 'nil': return set()
    if t == 'say': return {s[1]}
    if t == 'seq': return baseletters(s[1]) | baseletters(s[2])
    return baseletters(s[1])
def app(x, t):
    if t[0] == 'nil': return x
    if t[0] == 'say': return ('seq', x, t)
    if t[0] == 'seq': return app(app(x, t[1]), t[2])
    return ('seq', x, t) if P.live(t[2]) else app(x, t[1])
def scripts(B, letters):
    S = {1: [P.NIL] + [('say', p) for p in letters]}
    for n in range(2, B + 1):
        S[n] = [(k, x, y) for a in range(1, n - 1) for x in S[a] for y in S[n - 1 - a] for k in ('seq', 'loop')]
    return [x for n in sorted(S) for x in S[n]]
# ---- REN
def pure_words(L):   # letters 0 or pointers 3..j+2 at position j
    return itertools.product(*[[0] + list(range(3, 3 + j)) for j in range(L)])
def scoped3(L): return itertools.product(*[range(3 + j) for j in range(L)])
bad = 0; n = 0
for d in (1, 2, 4):
    f = lambda p, d=d: Q.target(d, p)
    for L in range(0, LW + 1):
        for a in scoped3(L):
            n += 1
            if sk(P.read(d + 1, tuple(f(p) for p in a))) != mapbase(f, sk(P.read(3, a))): bad += 1
print(f'(REN) f = target d (i=3, j=d+1), d in 1,2,4, all words scoped at 3 of length<={LW}: {n}; failures {bad}', flush=True)
bad = 0; n = 0
f = lambda p: Q.high(4, p)
for L in range(0, LW + 2):
    for a in pure_words(L):
        n += 1
        if sk(P.read(4, tuple(f(p) for p in a))) != mapbase(f, sk(P.read(3, a))): bad += 1
print(f'(REN) f = high 4 (i=3, j=4), all pure words of length<={LW+1}: {n}; failures {bad}', flush=True)
# ---- PROC, PROC-N, APP-N
i = 5
Zs = [z for z in scripts(BS, [5, 0]) if baseletters(z) <= {i}]      # exponents may use letters 0 and 5
ex, _ = G.gen(4, 2, [O0, O1]); pool = [u for w in sorted(ex) for u in ex[w]][:3]
K = tuple(pool); d = 3
xs1 = [('say', 0), ('say', 2), ('loop', ('say', 1), ('say', 0)), ('loop', ('seq', ('say', 1), P.NIL), ('loop', ('say', 0), ('say', 0)))]
bad = 0; n = 0
for x in xs1:
    c = P.scriptToCnf(d, K, x); assert len(c) == 1
    for Z in Zs:
        n += 1
        if P.scriptToCnf(d, K, P.process(i, x, Z)) != ((c[0][0], P.oadd(c[0][1], P.cnf(Z))),): bad += 1
print(f'(PROC) {len(Zs)} scripts Z of size<={BS} with every base letter the cut, 4 one-term x: {n}; failures {bad}', flush=True)
xs2 = scripts(3, [0, 5])
bad = 0; n = 0
for x in xs2:
    for Z in Zs:
        n += 1
        if P.cnf(P.process(i, x, Z)) != P.omul_pow(P.cnf(x), P.cnf(Z)): bad += 1
print(f'(PROC-N) same Z, {len(xs2)} scripts x of size<=3: {n}; failures {bad}', flush=True)
allZ = scripts(BS, [0, 5]); bad = 0; n = 0
for x in xs2:
    for Z in allZ:
        n += 1
        if P.cnf(app(x, Z)) != P.oadd(P.cnf(x), P.cnf(Z)): bad += 1
print(f'(APP-N) {len(xs2)} x, all {len(allZ)} scripts Z of size<={BS} over 2 letters: {n}; failures {bad}', flush=True)
# ---- RAISE, JOIN
bad = 0; n = 0; PW = []
for L in range(0, LW + 2):
    for u in pure_words(L):
        PW.append(u); n += 1
        if P.cnf(P.read(3, (0,) + Q.rise(4, u))) != P.opow(P.cnf(P.read(3, u))): bad += 1
print(f'(RAISE) all pure words of length<={LW+1}: {n}; failures {bad}', flush=True)
small = [u for u in PW if len(u) <= 4]; bad = 0; n = 0
for u in small:
    for v in small:
        n += 1
        if P.cnf(P.read(3, Q.join(u, v))) != P.oadd(P.cnf(P.read(3, u)), P.cnf(P.read(3, v))): bad += 1
print(f'(JOIN) pure words of length<=4: {n} pairs; failures {bad}', flush=True)
# ---- PW
def notations(N):
    by = {0: [()]}
    for m in range(1, N + 1):
        out = []
        for ne in range(0, m):
            for e in by[ne]:
                for c in (1, 2, 3):
                    for rest in by[m - 1 - ne]:
                        if not rest or P.ocmp(rest[0][0], e) == LT: out.append(((e, c),) + rest)
        by[m] = out
    return [x for m in sorted(by) for x in by[m]]
NOT = notations(NN); bad = 0; badl = 0
for f in NOT:
    w = Q.powerWord(f)
    if P.cnf(P.read(3, w)) != f: bad += 1
    if not all((p == 0 or 3 <= p < 3 + j) for j, p in enumerate(w)): badl += 1
print(f'(PW) {len(NOT)} notations of size<={NN}, coefficients<=3: cnf(read 3 (powerWord f)) != f in {bad}; powerWord f not a pure word in {badl}', flush=True)
# ---- notation identities (port arithmetic)
A = notations(3); bad = 0; n = 0
mp = P.omul_pow
for a in A:
    bad += (P.oadd(a, O0) != a) + (P.oadd(O0, a) != a) + (mp(a, O0) != a) + (mp(O0, a) != O0) + (mp(O1, a) != P.opow(a))
    for b in A:
        for c in A:
            n += 1
            bad += (P.oadd(P.oadd(a, b), c) != P.oadd(a, P.oadd(b, c))) + (mp(mp(a, b), c) != mp(a, P.oadd(b, c)))
print(f'(NOT) {len(A)} notations of size<=3: {n} triples; failures {bad}')
