"""Step A: halting enumerations for obligations 7 and 6.

(7)  for every Mixed t of size <= B7 (legal and illegal words, see gen) and n in {0,1,2}:
        cmpExpr (toExpr n t) (toExpr (n+1) t) != gt
(6)  for all scripts s, t of size <= B6 over letters < 3 with s live, every d <= 3 and kids from POOL:
        cmpCnf (scriptToCnf 0 elim0 t) (cnfMulPow (scriptToCnf d kids s) (cnf t)) != gt
     (scriptToCnf 0 elim0 t is the exponent read as a sum: every letter counts 1.)
Mixed size: seed 1, raise 1+|t|, move 1+|p|+|q|+sum|kids|+len(word).
Script size: nil 1, say 1, seq/loop 1+|s|+|t|.
"""
import sys, itertools
import port as P
from port import LT, EQ, GT
B7 = int(sys.argv[1]); B6 = int(sys.argv[2])
SEED = ('seed',)
mixed = {}
def words(d, L, legal_only):
    # all words of length L; legal: w[k] < d+k ; otherwise letters up to d+k (one beyond scope)
    rngs = [range(d + k) if legal_only else range(d + k + 1) for k in range(L)]
    return itertools.product(*rngs)
def compositions(total, parts):
    if parts == 0:
        if total == 0: yield ()
        return
    for a in range(1, total - parts + 2):
        for r in compositions(total - a, parts - 1): yield (a,) + r
def gen_mixed(B, legal_only):
    M = {1: [SEED]}
    for s in range(2, B + 1):
        out = [('raise', t) for t in M[s - 1]]
        # move: 1 + |p| + |q| + sum kids + L = s
        for d in range(0, s):
            for L in range(0, s):
                rest = s - 1 - L
                if rest < 2 + d: continue
                for comp in compositions(rest, 2 + d):
                    pools = [M[c] for c in comp]
                    ws = list(words(d, L, legal_only))
                    if not ws: continue
                    for parts in itertools.product(*pools):
                        p, q, kids = parts[0], parts[1], tuple(parts[2:])
                        for w in ws:
                            out.append(('move', p, q, d, kids, tuple(w)))
        M[s] = out
    return [t for s in sorted(M) for t in M[s]]

for legal_only in (True, False):
    ts = gen_mixed(B7 if legal_only else B7 - 1, legal_only)
    bad = 0; eqs = 0; tot = 0
    for t in ts:
        for n in (0, 1, 2):
            r = P.cmpE(P.toExpr(n, t), P.toExpr(n + 1, t)); tot += 1
            if r == GT:
                bad += 1
                if bad <= 3: print('COUNTEREXAMPLE (7):', n, t)
            elif r == EQ: eqs += 1
    print(f'(7) words {"legal" if legal_only else "letters up to one beyond scope"}; size<={B7 if legal_only else B7-1}: '
          f'{len(ts)} Mixed terms x 3 stages = {tot} instances; gt: {bad}; eq: {eqs}; lt: {tot-bad-eqs}', flush=True)
    if legal_only: legal_terms = ts

# ---- (6)
def gen_scripts(B, letters):
    S = {1: [P.NIL] + [('say', p) for p in range(letters)]}
    for s in range(2, B + 1):
        out = []
        for a in range(1, s - 1):
            b = s - 1 - a
            if b < 1: continue
            for x in S.get(a, []):
                for y in S.get(b, []):
                    out.append(('seq', x, y)); out.append(('loop', x, y))
        S[s] = out
    return S
S = gen_scripts(B6, 3)
allS = [x for s in sorted(S) for x in S[s]]
# pool of kid expressions: images toExpr 0 / toExpr 1 of the smallest legal Mixed terms, distinct
pool = []
for t in legal_terms:
    for n in (0, 1):
        e = P.toExpr(n, t)
        if e not in pool: pool.append(e)
    if len(pool) >= 6: break
pool = pool[:6]
print('kid pool:', len(pool), 'expressions')
tot = 0; bad = 0; eqs = 0
kidsets = [(d, k) for d in range(0, 4) for k in itertools.product(pool, repeat=d)]
pairs = 0
for s in allS:
    if not P.live(s): continue
    for t in allS:
        if P.wt.__wrapped__ is None: pass
        # size bound on the loop node: |s|+|t|+1 <= B6
        pairs += 1
        ft = P.cnf(t); et = P.scriptToCnf(0, (), t)
        for (d, kids) in kidsets:
            prod = P.cnfMulPow(P.scriptToCnf(d, kids, s), ft)
            r = P.cmpC(et, prod); tot += 1
            if r == GT:
                bad += 1
                if bad <= 3: print('COUNTEREXAMPLE (6):', s, t, d, kids)
            elif r == EQ: eqs += 1
print(f'(6) scripts of size<={B6} over 3 letters: {len(allS)} scripts; live s x any t = {pairs} pairs x {len(kidsets)} (d,kids) = {tot} instances; gt: {bad}; eq: {eqs}')
# dead-base control: the statement fails without liveness
c = 0
for s in allS:
    if P.live(s): continue
    for t in allS:
        if P.cmpC(P.scriptToCnf(0, (), t), P.cnfMulPow(P.scriptToCnf(0, (), s), P.cnf(t))) == GT: c += 1
print(f'control, dead base script: gt in {c} pairs (liveness is needed)')
