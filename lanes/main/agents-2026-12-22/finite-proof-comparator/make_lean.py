"""Write Validate.lean: evaluation in Lean of instances whose value the Python port predicts."""
import random, itertools
import port as P, port2 as Q
from stepA_gen import gen_mixed
random.seed(7)
legal = gen_mixed(8, True)
rich = [t for t in legal if t[0] == 'move' and t[3] >= 1 and len(t[5]) >= 1] + [t for t in legal if t[0] == 'raise' and t[1][0] == 'move' and len(t[1][5]) >= 2]
sample = random.sample(rich, 8) + random.sample(legal, 4)
ill = [t for t in gen_mixed(6, False) if not P.legal(t)]
sample += random.sample(ill, 2)
L = []
L.append('import LogicUnity.CrossRepo.PointerCoverNormalOrder')
L.append('open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed')
L.append('open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal')
L.append('namespace Validate')
for i, t in enumerate(sample): L.append(f'def t{i} : Mixed := {P.lean_mixed(t)}')
exp = []
names = [f't{i}' for i in range(len(sample))]
ords = {P.LT: 'Ordering.lt', P.EQ: 'Ordering.eq', P.GT: 'Ordering.gt'}
# cmp matrix
row = []; 
for i, a in enumerate(sample):
    for j, b in enumerate(sample):
        row.append((f'Mixed.cmp t{i} t{j}', ords[Q.mcmp(a, b)]))
L.append('#eval [' + ', '.join(x for x, _ in row) + ']')
exp.append('[' + ', '.join(y for _, y in row) + ']')
row = [(f'Mixed.test t{i} t{j}', 'true' if Q.cover(a, b) else 'false') for i, a in enumerate(sample) for j, b in enumerate(sample)]
L.append('#eval [' + ', '.join(x for x, _ in row) + ']')
exp.append('[' + ', '.join(y for _, y in row) + ']')
# canonical: shape equality through mutual covering, on the legal ones
row = []
for i, a in enumerate(sample[:12]):
    c = Q.canonical(a)
    L.append(f'def c{i} : Mixed := {P.lean_mixed(c)}')
    row.append((f'(Mixed.test (canonical t{i}) c{i} && Mixed.test c{i} (canonical t{i}))', 'true'))
L.append('#eval [' + ', '.join(x for x, _ in row) + ']')
exp.append('[' + ', '.join(y for _, y in row) + ']')
# obligation 7
row = [(f'cmpExpr (Mixed.toExpr {n} t{i}) (Mixed.toExpr {n+1} t{i})', ords[P.cmpE(P.toExpr(n, a), P.toExpr(n + 1, a))]) for i, a in enumerate(sample) for n in (0, 1)]
L.append('#eval [' + ', '.join(x for x, _ in row) + ']')
exp.append('[' + ', '.join(y for _, y in row) + ']')
# obligation 6 on a few scripts, kids = toExpr 0 of sample terms
scr = [(('seq', ('say', 0), ('say', 1)), ('say', 0)), (('say', 2), ('loop', ('say', 0), ('say', 1))),
       (('loop', ('say', 0), ('say', 0)), ('seq', ('say', 1), ('loop', ('say', 0), ('say', 0)))), (('say', 0), P.NIL)]
row = []
for (s, t) in scr:
    for d, ks in ((0, ()), (2, (0, 1))):
        kids = tuple(P.toExpr(0, sample[k]) for k in ks)
        kl = 'Fin.elim0' if d == 0 else '![' + ', '.join(f'Mixed.toExpr 0 t{k}' for k in ks) + ']'
        et = P.scriptToCnf(0, (), t); prod = P.cnfMulPow(P.scriptToCnf(d, kids, s), P.cnf(t))
        fuel = P.cnfWt(et) + P.cnfWt(prod) + 1
        row.append((f'cmpCnfFuel {fuel} (scriptToCnf 0 Fin.elim0 {P.lean_script(t)}) (cnfMulPow (scriptToCnf {d} {kl} {P.lean_script(s)}) (cnf {P.lean_script(t)}))', ords[P.cmpC(et, prod)]))
L.append('#eval [' + ', '.join(x for x, _ in row) + ']')
exp.append('[' + ', '.join(y for _, y in row) + ']')
L2 = []
k = 0
for line in L:
    if line.startswith('#eval ['):
        L2.append('#eval (' + line[6:] + ' == ' + exp[k] + ', ' + str(exp[k].count(',') + 1) + ')'); k += 1
    else: L2.append(line)
L = L2
L.append('end Validate')
open('Validate.lean', 'w').write('\n'.join(L) + '\n')
open('Validate.expected', 'w').write('\n'.join(exp) + '\n')
print(len(sample), 'terms;', sum(e.count(',') + 1 for e in exp), 'evaluated values expected')
