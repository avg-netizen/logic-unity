"""Auxiliary lemmas of the paper argument, tested on RAW expressions (no normal-form hypothesis)
and, where a law fails on raw data, on chain-sorted Cnfs.
argv: W (weight bound for Expr; Cnf weight <= W-3), NS stages, NE exponents, WS small bound for triple tests."""
import sys, itertools
import port as P
from port import LT, EQ, GT
W = int(sys.argv[1]); NS = int(sys.argv[2]); NE = int(sys.argv[3]); WS = int(sys.argv[4])
EXPS = [P.O0, P.O1, P.opow(P.O1)][:NE]
def chain_ok(c):
    return all(P.cmpOptExp(c[i+1][0], c[i+1][1], c[i][0], c[i][1]) != GT for i in range(len(c)-1))
def gen(W):
    exprs = {1: ['S']}; cnfs = {0: [()]}
    for w in range(1, W + 1):
        out = []
        for hw in range(1, w + 1):
            heads = [(None, e) for e in EXPS] if hw == 1 else [(a, e) for a in exprs.get(hw - 1, []) for e in EXPS]
            for h in heads:
                for t in cnfs.get(w - hw, []): out.append((h,) + t)
        cnfs[w] = out
        ex = []
        if w >= 3:
            for wp in range(1, w - 1):
                for wq in range(1, w - wp):
                    for p in exprs.get(wp, []):
                        for q in exprs.get(wq, []):
                            for c in cnfs.get(w - 1 - wp - wq, []):
                                for n in range(NS): ex.append(('M', n, p, q, c))
            exprs[w] = ex
        else: exprs.setdefault(w, [])
    return exprs, cnfs
exprs, cnfs = gen(W)
E = [u for w in sorted(exprs) for u in exprs[w]]
C = [c for w in sorted(cnfs) for c in cnfs[w] if w <= W - 3]
print(f'raw universe: weight<={W}, stages<{NS}, {NE} exponents: {len(E)} Expr, {len(C)} Cnf (cnfWt<={W-3})', flush=True)

# s1 scan
def s3(u, x): return P.cmpCE(u[4], x)
def s2(u, x):
    r = P.cmpE(u[3], x)
    return GT if r == GT else (P.cnfIsNilOrd(u[4]) if r == EQ else s3(u, x))
def s1(u, x): return s2(u, x) if P.cmpE(u[2], x) == LT else GT

# T1: lemma (A)
bad = 0; n = 0; ngt = 0; neq = 0
for u in E:
    if u == 'S': continue
    for x in E:
        n += 1; s = s1(u, x); r = P.cmpE(u, x)
        if s == GT:
            ngt += 1
            if r != GT: bad += 1; print('A-gt FAIL', u, x)
        elif s == EQ:
            neq += 1
            if r == LT: bad += 1; print('A-eq FAIL', u, x)
print(f'T1 lemma (A) [scan of components bounds the comparison]: {n} pairs (scan gt: {ngt}, eq: {neq}); failures {bad}', flush=True)
# T9: parts
bad = 0
for u in E:
    if u == 'S': continue
    if P.cmpE(u[2], u) != LT or P.cmpE(u[3], u) == GT or P.cmpCE(u[4], u) == GT: bad += 1
    if P.cmpE(u[3], u) == EQ and u[4] != (): bad += 1
print(f'T9 parts (p < u, q <= u, q = u only if c = [], c <= u): {len(E)-1} moves; failures {bad}')
# T2: embedding
bad = 0
for c in C:
    for v in E:
        if P.cmpCE(c, v) != P.cmpC(c, ((v, P.O0),)): bad += 1
bad2 = sum(1 for u in E[:300] for v in E[:300] if P.cmpE(u, v) != P.cmpC(((u, P.O0),), ((v, P.O0),)))
print(f'T2 embedding cmpCnfExpr c v = cmpCnf c [(some v,0)]: {len(C)*len(E)} pairs, failures {bad}; cmpExpr u v = cmpCnf [(some u,0)] [(some v,0)]: failures {bad2}', flush=True)

# small universe for triple-type tests
exS, cnS = gen(WS)
ES = [u for w in sorted(exS) for u in exS[w]]
CS = [c for w in sorted(cnS) for c in cnS[w] if w <= WS - 2]
CSs = [c for c in CS if chain_ok(c)]
print(f'small universe: {len(ES)} Expr (weight<={WS}), {len(CS)} Cnf (cnfWt<={WS-2}), of which chain-sorted {len(CSs)}', flush=True)
# T3: move monotone (raw)
bad = 0; n = 0
lePP = [(p, p2) for p in ES for p2 in ES if P.cmpE(p, p2) != GT]
leCC = [(c, c2) for c in CS for c2 in CS if P.cmpC(c, c2) != GT]
import random
random.seed(1)
lePPs = lePP if len(lePP) <= 300 else random.sample(lePP, 300)
for (p, p2) in lePPs:
    for (q, q2) in lePPs:
        for (c, c2) in (leCC if len(leCC) <= 200 else random.sample(leCC, 200)):
            for st in range(NS):
                n += 1
                if P.cmpE(('M', st, p, q, c), ('M', st, p2, q2, c2)) == GT:
                    bad += 1
                    if bad <= 3: print('MOVE-MONO FAIL', st, p, q, c, '|', p2, q2, c2)
print(f'T3 move monotone (p<=p\', q<=q\', c<=c\' => move n p q c <= move n p\' q\' c\'), raw: {n} instances '
      f'({len(lePPs)} of {len(lePP)} ordered Expr pairs, sampled if fewer); failures {bad}', flush=True)
# T4: cnfAdd laws, raw vs sorted
def addlaws(CC, name):
    f1 = f2 = f3 = f4 = n = fs = 0
    for xs in CC:
        for ys in CC:
            s = P.cnfAdd(xs, ys); n += 1
            if P.cmpC(xs, s) == GT: f1 += 1
            if P.cmpC(ys, s) == GT: f2 += 1
            if not chain_ok(s): fs += 1
    for (xs, xs2) in [(a, b) for a in CC for b in CC if P.cmpC(a, b) != GT]:
        for ys in CC:
            if P.cmpC(P.cnfAdd(xs, ys), P.cnfAdd(xs2, ys)) == GT: f3 += 1
            if P.cmpC(P.cnfAdd(ys, xs), P.cnfAdd(ys, xs2)) == GT: f4 += 1
    print(f'T4 cnfAdd on {name} ({len(CC)} Cnf, {n} pairs): xs<=xs+ys fails {f1}; ys<=xs+ys fails {f2}; '
          f'monotone left fails {f3}; monotone right fails {f4}; result not chain-sorted {fs}', flush=True)
addlaws(CS, 'raw Cnf'); addlaws(CSs, 'chain-sorted Cnf')
# T5: cnfMulPow
def mullaws(CC, name):
    f1 = f2 = f3 = 0
    for xs in CC:
        for f in EXPS:
            if P.cmpC(xs, P.cnfMulPow(xs, f)) == GT: f1 += 1
            for g in EXPS:
                if P.ocmp(f, g) != GT and P.cmpC(P.cnfMulPow(xs, f), P.cnfMulPow(xs, g)) == GT: f3 += 1
            for ys in CC:
                if P.cmpC(xs, ys) != GT and P.cmpC(P.cnfMulPow(xs, f), P.cnfMulPow(ys, f)) == GT: f2 += 1
    print(f'T5 cnfMulPow on {name}: xs<=xs*w^f fails {f1}; monotone in xs fails {f2}; monotone in f fails {f3}', flush=True)
mullaws(CS, 'raw Cnf'); mullaws(CSs, 'chain-sorted Cnf')
# T6/T7: scriptToCnf sorted, monotone in kids
def gen_scripts(B, letters):
    S = {1: [P.NIL] + [('say', p) for p in range(letters)]}
    for s in range(2, B + 1):
        out = []
        for a in range(1, s - 1):
            for x in S.get(a, []):
                for y in S.get(s - 1 - a, []):
                    out.append(('seq', x, y)); out.append(('loop', x, y))
        S[s] = out
    return [x for s in sorted(S) for x in S[s]]
SC = gen_scripts(5, 3)
pool = ES[:7]
uns = 0; mono = 0; n6 = 0; n7 = 0
kidsets = [k for d in range(0, 3) for k in itertools.product(pool, repeat=d)]
for s in SC:
    for k in kidsets:
        n6 += 1
        c = P.scriptToCnf(len(k), k, s)
        if not chain_ok(c): uns += 1
        for k2 in kidsets:
            if len(k2) == len(k) and all(P.cmpE(a, b) != GT for a, b in zip(k, k2)):
                n7 += 1
                if P.cmpC(c, P.scriptToCnf(len(k2), k2, s)) == GT: mono += 1
print(f'T6 scriptToCnf d kids s is chain-sorted ({len(SC)} scripts of size<=5 over 3 letters, d<=2, kids from {len(pool)} raw Expr): '
      f'{n6} instances; failures {uns}')
print(f'T7 scriptToCnf monotone in the kids (pointwise <=): {n7} instances; failures {mono}')
