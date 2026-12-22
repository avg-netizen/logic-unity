"""(F1) the literal fuelled comparator (fuel wt u + wt v + 1) equals the unfuelled recursion used by
     the enumerations, on all pairs of raw Expr of weight <= W.
(C3) for pure scripts t (every letter counts one): scriptToCnf 0 elim0 t = the list of exponents of
     the Cantor normal form of cnf t, with multiplicity; all scripts of size <= BS over 1 letter."""
import sys
import port as P, stepC_gen as G
from port import O0, O1
W = int(sys.argv[1]); BS = int(sys.argv[2])
ex, _ = G.gen(W, 2, [O0, O1]); E = [u for w in sorted(ex) for u in ex[w]]
bad = sum(1 for u in E for v in E if P.cmpExprRef(u, v) != P.cmpE(u, v))
print(f'(F1) {len(E)**2} pairs of raw Expr of weight<={W}: fuelled != unfuelled in {bad}')
S = {1: [P.NIL, ('say', 0)]}
for s in range(2, BS + 1):
    S[s] = [(k, x, y) for a in range(1, s - 1) for x in S[a] for y in S[s - 1 - a] for k in ('seq', 'loop')]
allS = [x for s in sorted(S) for x in S[s]]
bad = 0
for t in allS:
    if P.scriptToCnf(0, (), t) != tuple((None, e) for (e, k) in P.cnf(t) for _ in range(k)): bad += 1
print(f'(C3) {len(allS)} scripts of size<={BS}: failures {bad}')
