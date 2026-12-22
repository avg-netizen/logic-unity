"""Step B test on RAW expressions: is the three-sorted comparator a total preorder on ALL
Expr/Cnf of weight <= W (stages < NS, exponents in EXPS), with no normal-form hypothesis?
Halting enumeration: all Expr of weight <= W, all Cnf of cnfWt <= W-3.
Check: skew-symmetry on all pairs; total-preorder (= transitivity for all mixed chains) by the
rank test: with L(x) = #{y : y < x}, the relation is a total preorder iff cmp(x,y) = sign(L(x)-L(y))
for all x,y (given skew-symmetry).  On failure, print the smallest violating triple."""
import sys, itertools
import port as P
from port import LT, EQ, GT
W = int(sys.argv[1]); NS = int(sys.argv[2]); EXPS = [P.O0, P.O1, P.opow(P.O1)][:int(sys.argv[3])]
SORTED_ONLY = len(sys.argv) > 4 and sys.argv[4] == 'sorted'

def chain_ok(c):
    return all(P.cmpOptExp(c[i+1][0], c[i+1][1], c[i][0], c[i][1]) != GT for i in range(len(c)-1))

exprs = {1: ['S']}       # by weight
cnfs = {0: [()]}         # by cnfWt
def gen():
    for w in range(1, W + 1):
        # cnfs of weight w (need exprs of weight < w)
        out = []
        for hw in range(1, w + 1):           # weight of head term
            heads = [(None, e) for e in EXPS] if hw == 1 else []
            if hw >= 2:
                heads += [(a, e) for a in exprs.get(hw - 1, []) for e in EXPS]
            for h in heads:
                for t in cnfs.get(w - hw, []):
                    c = (h,) + t
                    if SORTED_ONLY and not chain_ok(c): continue
                    out.append(c)
        cnfs[w] = out
        if w >= 3:
            ex = []
            for wp in range(1, w - 1):
                for wq in range(1, w - wp):
                    wc = w - 1 - wp - wq
                    for p in exprs.get(wp, []):
                        for q in exprs.get(wq, []):
                            for c in cnfs.get(wc, []):
                                for n in range(NS):
                                    ex.append(('M', n, p, q, c))
            exprs[w] = ex
        else:
            exprs.setdefault(w, [])
gen()
E = [u for w in sorted(exprs) for u in exprs[w] if w <= W]
C = [c for w in sorted(cnfs) for c in cnfs[w] if w <= W - 3]
print(f'W={W} stages<{NS} exps={len(EXPS)} sorted_only={SORTED_ONLY}: {len(E)} Expr, {len(C)} Cnf', flush=True)
X = [('E', u) for u in E] + [('C', c) for c in C]
def cmp(x, y):
    if x[0] == 'E':
        if y[0] == 'E': return P.cmpE(x[1], y[1])
        return -P.cmpCE(y[1], x[1])
    if y[0] == 'E': return P.cmpCE(x[1], y[1])
    return P.cmpC(x[1], y[1])
N = len(X)
import array
M = [bytearray(N) for _ in range(N)]
skew = 0; refl = 0
for i in range(N):
    xi = X[i]; row = M[i]
    for j in range(N):
        row[j] = cmp(xi, X[j]) + 1
for i in range(N):
    if M[i][i] != 1:
        refl += 1
        if refl <= 3: print('NOT REFLEXIVE', X[i])
    for j in range(i + 1, N):
        if M[i][j] + M[j][i] != 2:
            skew += 1
            if skew <= 5: print('SKEW FAIL', X[i], X[j], M[i][j]-1, M[j][i]-1)
print(f'pairs={N*N} reflexivity failures={refl} skew failures={skew}', flush=True)
L = [sum(1 for j in range(N) if M[j][i] == 0) for i in range(N)]
bad = 0; first = None
for i in range(N):
    for j in range(N):
        s = (L[i] > L[j]) - (L[i] < L[j])
        if M[i][j] - 1 != s:
            bad += 1
            if first is None: first = (i, j)
print(f'rank-test disagreements={bad}')
if bad:
    # find a smallest violating triple x<=y<=z but x>z, or eq-chain failures
    best = None
    for i in range(N):
        for j in range(N):
            if M[i][j] == 2: continue        # need x <= y
            for k in range(N):
                if M[j][k] == 2: continue    # y <= z
                r = M[i][k]
                okk = (r != 2) and not (r == 1 and (M[i][j] == 0 or M[j][k] == 0))
                if not okk:
                    def size(x): return P.wt(x[1]) if x[0] == 'E' else P.cnfWt(x[1])
                    s = size(X[i]) + size(X[j]) + size(X[k])
                    if best is None or s < best[0]:
                        best = (s, X[i], X[j], X[k], M[i][j]-1, M[j][k]-1, M[i][k]-1)
        if best and i > 400: break
    print('SMALLEST VIOLATION FOUND:', best)
else:
    print('TOTAL PREORDER on the enumerated set: yes')
