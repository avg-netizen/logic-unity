"""The induction statement of the paper argument for L2, tested directly.

val_n : Four-term -> Cnf   (stage n)      ord : pure Four-term -> ordinal < eps0
  atom 0 -> []   atom 1 -> [(none,0)]   atom 2 -> [(some seed,0)]
  branch 0 x y _ -> cnfAdd (val x) (val y)         branch 1 x y _ -> cnfMulPow (val x) (ord y)
  branch 2 x y z -> [(some (move n (ex x) (ex y) (val z)), 0)]      branch 3 _ _ z -> val_{n+1} z
(C0)  val_n (shape p) = [(some (toExpr n p), 0)]
(b*)  for all subterms x, y of shapes of legal Mixed terms of size <= B, n in {0,1}:
        Four.Emb x y  ->  cmpCnf (val_n x) (val_n y) != gt
(Mono) n<=n', p<=p', q<=q', c<=c'  ->  move n p q c <= move n' p' q' c'   (raw expressions)
argv: B  WS"""
import sys, random
import port as P, port2 as Q
from port import LT, EQ, GT, O0, O1
from stepA_gen import gen_mixed
B = int(sys.argv[1]); WS = int(sys.argv[2])
def ordp(x):
    if x[0] == 'a':
        assert x[1] in (0, 1); return O0 if x[1] == 0 else O1
    _, j, a, b, c = x
    assert j in (0, 1)
    return P.oadd(ordp(a), ordp(b)) if j == 0 else P.omul_pow(ordp(a), ordp(b))
memo = {}
def val(n, x):
    k = (n, x)
    if k in memo: return memo[k]
    if x[0] == 'a':
        r = () if x[1] == 0 else ((None, O0),) if x[1] == 1 else (('S', O0),)
        assert x[1] != 3
    else:
        _, j, a, b, c = x
        if j == 0: r = P.cnfAdd(val(n, a), val(n, b))
        elif j == 1: r = P.cnfMulPow(val(n, a), ordp(b))
        elif j == 2: r = ((('M', n, ex(n, a), ex(n, b), val(n, c)), O0),)
        else: r = val(n + 1, c)
    memo[k] = r; return r
def ex(n, x):
    v = val(n, x); assert len(v) == 1 and v[0][0] is not None and v[0][1] == O0
    return v[0][0]
legal = gen_mixed(B, True)
bad = 0
for p in legal:
    for n in (0, 1):
        if val(n, Q.shape(p)) != ((P.toExpr(n, p), O0),): bad += 1
print(f'(C0) val_n (shape p) = [(some (toExpr n p),0)]: {len(legal)} legal Mixed terms of size<={B} x 2 stages; failures {bad}', flush=True)
subs = set()
def collect(x):
    if x in subs: return
    subs.add(x)
    if x[0] == 'b':
        for y in x[2:]: collect(y)
for p in legal: collect(Q.shape(p))
subs = sorted(subs, key=repr)
ne = 0; bad = 0; npairs = 0
for x in subs:
    for y in subs:
        npairs += 1
        if Q.emb(x, y):
            for n in (0, 1):
                ne += 1
                if P.cmpC(val(n, x), val(n, y)) == GT:
                    bad += 1
                    if bad <= 3: print('COUNTEREXAMPLE (b*):', n, x, y)
print(f'(b*) {len(subs)} distinct subterms of these shapes, {npairs} ordered pairs, embedded pairs x 2 stages = {ne} instances; failures {bad}', flush=True)

# (Mono) general, raw
import stepC_gen as G
exS, cnS = G.gen(WS, 2, [O0, O1])
ES = [u for w in sorted(exS) for u in exS[w]]
CS = [c for w in sorted(cnS) for c in cnS[w] if w <= WS - 2]
random.seed(2)
lePP = [(p, p2) for p in ES for p2 in ES if P.cmpE(p, p2) != GT]
leCC = [(c, c2) for c in CS for c2 in CS if P.cmpC(c, c2) != GT]
sPP = random.sample(lePP, min(150, len(lePP))); sCC = random.sample(leCC, min(150, len(leCC)))
bad = 0; n = 0
for (p, p2) in sPP:
    for (q, q2) in sPP:
        for (c, c2) in sCC:
            for (a, b) in ((0, 1), (0, 2), (1, 2)):
                n += 1
                if P.cmpE(('M', a, p, q, c), ('M', b, p2, q2, c2)) == GT:
                    bad += 1
                    if bad <= 3: print('MONO FAIL', a, p, q, c, '|', b, p2, q2, c2)
print(f'(Mono) with n < n\' (raw, {len(ES)} Expr weight<={WS}, {len(CS)} Cnf; {len(sPP)} sampled <=-pairs of Expr, {len(sCC)} of Cnf): {n} instances; failures {bad}', flush=True)
