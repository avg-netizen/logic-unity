"""(8b) print-then-compile.  For e Printable at stage i (stages non-decreasing along branches, no `none`
atom) :   toExpr i (realize i e)  vs  e.
Universe R: all raw Printable-0 Expr of weight <= W, stages < 2, exponents from EXPS.
Reports: syntactic equality, comparator equality, split by hereditarily chain-sorted or not.
Also the script read back from the printed word, and its shape."""
import sys
import port as P, port2 as Q
from port import LT, EQ, GT, O0, O1
W = int(sys.argv[1]); NE = int(sys.argv[2])
w_ = P.opow(O1)
ALL = [O0, O1, w_, ((O0, 2),), P.oadd(w_, O1), ((O1, 2),), P.opow(((O0, 2),)), P.opow(w_), P.oadd(P.opow(w_), w_)]
EXPS = ALL[:NE]
def chain_ok(c):
    return all(P.cmpOptExp(c[i+1][0], c[i+1][1], c[i][0], c[i][1]) != GT for i in range(len(c)-1))
def hsorted(u):
    if u == 'S': return True
    return hsorted(u[2]) and hsorted(u[3]) and chain_ok(u[4]) and all(hsorted(o) for (o, f) in u[4])
def minstage(u): return 10**9 if u == 'S' else u[1]
# generate Printable expressions by weight: printable at stage i means stage j >= i and parts printable at j
def gen(W, NS):
    ex = {1: ['S']}; cn = {0: [()]}
    for w in range(1, W + 1):
        out = []
        for hw in range(2, w + 1):
            for a in ex.get(hw - 1, []):
                for e in EXPS:
                    for t in cn.get(w - hw, []): out.append(((a, e),) + t)
        cn[w] = out
        lst = []
        if w >= 3:
            for wp in range(1, w - 1):
                for wq in range(1, w - wp):
                    for p in ex[wp]:
                        for q in ex[wq]:
                            for c in cn.get(w - 1 - wp - wq, []):
                                m = min([minstage(p), minstage(q)] + [minstage(o) for (o, f) in c])
                                for n in range(NS):
                                    if n <= m: lst.append(('M', n, p, q, c))
            ex[w] = lst
        else: ex.setdefault(w, [])
    return [u for w in sorted(ex) for u in ex[w]]
E = gen(W, 2)
st = {True: [0, 0, 0], False: [0, 0, 0]}   # [count, syntactically equal, comparator-equal]
firstbad = None; legal_fail = 0
for e in E:
    m = Q.realize(0, e)
    if not P.legal(m): legal_fail += 1
    back = P.toExpr(0, m)
    h = hsorted(e)
    st[h][0] += 1
    if back == e: st[h][1] += 1
    if P.cmpE(back, e) == EQ: st[h][2] += 1
    elif h and firstbad is None: firstbad = (e, back)
print(f'Printable-0 raw Expr of weight<={W}, stages<2, {len(EXPS)} exponents: {len(E)}; realize not legal: {legal_fail}')
for h in (True, False):
    print(f'  hereditarily chain-sorted={h}: {st[h][0]} expressions; toExpr 0 (realize 0 e) = e syntactically: {st[h][1]}; comparator-equal: {st[h][2]}')
if firstbad: print('  FIRST sorted failure:', firstbad)
# stage i = 1 as well
E1 = [e for e in E if minstage(e) >= 1]
b = sum(1 for e in E1 if hsorted(e) and P.toExpr(1, Q.realize(1, e)) != e)
print(f'  stage 1: {sum(1 for e in E1 if hsorted(e))} sorted expressions Printable at 1; toExpr 1 (realize 1 e) != e: {b}')
# the script read back, on one example
s = (('S', w_), ('S', O1), ('S', O0))
d = len(s); word = Q.digits(d, 0, s)
print('example sum', s); print('  word', word); print('  script', P.read(d, word))
