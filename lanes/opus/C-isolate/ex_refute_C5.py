"""Exact (Fractions) check of a dimension-3 counterexample to LU-C-C5, found by altlp.py
(seed 53, all-live mode) and rounded by hand.  Upper triangular, first entries 1, markers
normalized; states 1 and 2 are both of kind (B) and both live; weakly orienting; no strict
rule.  Isolating state 1 breaks rules t0 and l0 at entry (0,2).  Also reports isolating 2."""
from fractions import Fraction as F
import numpy as np
SY = ['0','1','2','f','t','L','R']
RULES = [('fR',['f','R'],['R']),('tR',['t','R'],['2','R']),
         ('f0',['f','0'],['0','f']),('f1',['f','1'],['0','t']),('f2',['f','2'],['1','f']),
         ('t0',['t','0'],['1','t']),('t1',['t','1'],['2','f']),('t2',['t','2'],['2','t']),
         ('l0',['L','0'],['L','t']),('l1',['L','1'],['L','f','f']),('l2',['L','2'],['L','f','t'])]
def m(rows): return np.array([[F(x) for x in r] for r in rows], dtype=object)
PSI = F(2)
M = {
 '0': m([[1,4,0,0],[0,PSI,1,0],[0,0,0,0],[0,0,0,1]]),
 '1': m([[1,4,4,0],[0,0,0,0],[0,0,0,0],[0,0,0,1]]),
 '2': m([[1,4,4,0],[0,0,0,0],[0,0,0,0],[0,0,0,1]]),
 'f': m([[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]]),
 't': m([[1,4,4,0],[0,0,0,0],[0,0,0,0],[0,0,0,1]]),
 'L': m([[1,4,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,1]]),
 'R': m([[1,0,0,0],[0,0,0,4],[0,0,0,4],[0,0,0,1]]),
}
def ev(M,w):
    P=M[w[0]]
    for c in w[1:]: P=P.dot(M[c])
    return P
def gaps(M): return {nm: ev(M,l)-ev(M,r) for nm,l,r in RULES}
def isolate(M,i):
    N={}
    for s in SY:
        A=M[s].copy(); A[i,:]=F(0); A[:,i]=F(0); N[s]=A
    return N
n=4
assert all(M[s][a,b]==0 for s in SY for a in range(n) for b in range(a))      # upper triangular
assert all(M[s][3,b]==(1 if b==3 else 0) for s in SY for b in range(n))       # bottom row
assert all(M[s][0,0]==1 for s in SY)
assert all(M['L'][a,b]==0 for a in (1,2) for b in range(n))                    # < normalized
assert all(M['R'][a,b]==0 for a in range(n) for b in (1,2))                    # > normalized
for i in (1,2):
    d={s:M[s][i,i] for s in SY}; print('state',i,'diag',{s:str(v) for s,v in d.items()},
      'kind (B):', d['t']==d['1']==d['2']==0 and d['f']!=0)
G=gaps(M)
print('weakly orients:', all(g[a,b]>=0 for g in G.values() for a in range(n) for b in range(n)))
print('(0,3) gaps:', {k:str(g[0,3]) for k,g in G.items()})
print('nonzero gaps:', [(k,(a,b),str(g[a,b])) for k,g in G.items() for a in range(n) for b in range(n) if g[a,b]!=0])
# liveness: one-letter witnesses
print('state 1 entered by', [s for s in SY if M[s][0,1]>0], 'left by', [s for s in SY if M[s][1,3]>0])
print('state 2 entered by', [s for s in SY if M[s][0,2]>0], 'left by', [s for s in SY if M[s][2,3]>0])
for i in (1,2):
    GI=gaps(isolate(M,i))
    bad=[(k,(a,b),str(g[a,b])) for k,g in GI.items() for a in range(n) for b in range(n) if g[a,b]<0]
    print('isolate',i,'-> violations:',bad if bad else 'none')
