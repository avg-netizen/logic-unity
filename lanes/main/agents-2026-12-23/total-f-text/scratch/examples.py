"""examples.py: the worked examples of ../TEXT.md, computed with the project's blp.py (Qi's operations).
Values of f are computed only where they are small; larger ones are given as iterates of F0(m) = m*2^m."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[5]
sys.path[:0] = [str(R/'tracks/A-reflection-algebra/code'), str(R/'lanes/main/agents-2026-12-23/zfc-lower/scratch')]
import blp as Q
from ribbon2 import tape2, expand, norm
B = ((0,1,2),1,(0,1,2,3),1)
def show(p): return ' '.join('('+','.join(map(str,r))+')/'+str(l) for r,l in zip(*p))
def tail(p): return show((p[0][2:],p[1][2:])) or '(zero tape)'
def run(p, m, stop=40):
    """the calls up to the zero tape or a successor row"""
    for _ in range(stop):
        c = Q.case(p); print(f'   {c:9} rows={Q.length(p):2}  {tail(p)}')
        if c in ('zero','successor'): return p
        p = Q.delete(p) if c == 'del' else Q.E(p,m) if c == 'limit' else Q.M(p)
def F(p, m):
    """f(p,m), only for small results"""
    while True:
        c = Q.case(p)
        if c == 'zero': assert m <= 64, 'too large'; return m*2**m
        if c == 'successor':
            p = Q.delete(p)
            for _ in range(2**m): m = F(p,m)
            return m
        p = Q.delete(p) if c == 'del' else Q.E(p,m) if c == 'limit' else Q.M(p)
def T(P, h): return tape2(P, [3+j*(h+1) for j in range(len(P))], h)

S = Q.blp(*B,(0,1,2,3,4),2)
print('A. zero tape:', [F(Q.ZERO,m) for m in (1,2,3)])
print('   S =', show(S), Q.case(S), ' f(S,1) =', F(S,1))
x = 2; it = []
for _ in range(2): x = x*2**x; it.append(x)
print('   f(S,2): iterates of F0 from 2:', it, '; 2048*2^2048 = 2^2059:', 2048*2**2048 == 2**2059)
A = Q.blp(*B,(0,3,4),1,(3,4,5),1); print('B. copying:', show(A), Q.case(A), '->', show(Q.M(A)))
for a, b in (Q.EX_COPY_1, Q.EX_COPY_2): print('   Figure:', show(a), '->', show(b), Q.copied(a) == b)
C = Q.blp(*B,(0,1,2,3,4),2,(2,3,4,5),1)
print('   completion:', show(C), '\n      copied:', show(Q.copied(C)), '\n      M:     ', show(Q.M(C)))
L = T([[],[0]],1); print('C. tape of (0)(1):', show(L), Q.is_blp(L))
for m in (1,2):
    p = Q.E(Q.delete(L) if Q.case(L)=='del' else L, m); print('   E(%d):'%m, tail(p)); print('   successor rows:', sum(r[:3]==(0,1,2) and len(r)==5 for r in p[0]))
print('   calls with m = 1:'); run(L,1)
P = [[],[0,0]]; t = T(P,2); print('D. tape of (0,0)(1,1):', show(t), Q.is_blp(t)); print('   P[1] =', expand(P,1), ' its tape:', tail(T(expand(P,1),2)))
q = Q.M(t); print('   M gives      ', tail(q), ' equal up to rows (0,i,i+1) at the end:', norm(q) == norm(T(expand(P,1),2)))
P = [[],[0,0],[1]]; print('   (0,0)(1,1)(2,0)[1] =', expand(P,1), ' [3] =', expand(P,3))
K = 2; SK = [[]]+[[j]*K for j in range(3)]; t = T(SK,K); print('E. R_2, %d rows:'%Q.length(t), show(t))
t = T([[]]+[[j] for j in range(3)],1); print('   R_1, %d rows:'%Q.length(t), show(t))
