"""(8) decomposed on legal sources: e = toExpr 0 p, f = tidy e.
e and f Printable at 0 and hereditarily chain-sorted; f = e in the comparator (8a);
toExpr 0 (realize 0 f) = f syntactically (8b)."""
import sys
import port as P, port2 as Q
from port import LT, EQ, GT
from stepA_gen import gen_mixed
def chain_ok(c):
    return all(P.cmpOptExp(c[i+1][0], c[i+1][1], c[i][0], c[i][1]) != GT for i in range(len(c)-1))
def hsorted(u):
    return u == 'S' or (hsorted(u[2]) and hsorted(u[3]) and chain_ok(u[4]) and all(o is not None and hsorted(o) for (o, f) in u[4]))
def printable(i, u):
    if u == 'S': return True
    _, j, a, b, s = u
    return i <= j and printable(j, a) and printable(j, b) and all(o is not None and printable(j, o) for (o, f) in s)
B = int(sys.argv[1]); legal = gen_mixed(B, True)
c = dict(e_sorted=0, e_print=0, f_sorted=0, f_print=0, a8=0, b8=0)
for p in legal:
    e = P.toExpr(0, p); f = Q.tidy(e)
    c['e_sorted'] += not hsorted(e); c['e_print'] += not printable(0, e)
    c['f_sorted'] += not hsorted(f); c['f_print'] += not printable(0, f)
    c['a8'] += P.cmpE(f, e) != EQ; c['b8'] += P.toExpr(0, Q.realize(0, f)) != f
print(f'{len(legal)} legal Mixed of size<={B}; failures:', c)
