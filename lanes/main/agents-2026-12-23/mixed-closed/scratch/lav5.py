"""lav5.py N: as lav.py, but A_N is stored by periods, and the test uses one table A_N for all entries < N (the value N means: at least N). Charts of the base and of tapes with 3 rows, entries < N."""
import sys, itertools
from lav import rows
N=int(sys.argv[1]);M=2**N
R=[None]*(M+1);R[M]=None
def ap(a,b):
    if a==M: return b
    p=R[a];return p[(b-1)%len(p)]
for a in range(M-1,0,-1):
    x=a+1;per=[x]
    while x!=M: x=ap(x,a+1);per.append(x)
    R[a]=per
v2=lambda x:(x&-x).bit_length()-1
A={}
for a in range(1,M):
    f=tuple(v2(ap(a,2**k)) for k in range(N));A.setdefault(v2(a),set()).add(f)
print('N',N,'maps by critical point',{c:len(s) for c,s in A.items()},'stored',sum(len(p) for p in R if p))
def row(xs,l): return any(all(f[xs[i]]==xs[i+l] for i in range(len(xs)-l)) for f in A.get(xs[0],()))
def triples():
    for c,s in A.items():
        for f in s:
            b=f[c]
            if b<N and f[b]<N: yield (c,b,f[b],f[f[b]])
Q=sorted({t for t in triples() if t[3]<N})
print('charts of the base',len(Q),Q[:60])
R3=list(rows(3));P={}
for q in Q:
    for d in range(q[3]+1,N):
        x=q+(d,);g=[(t,l) for t,l in R3 if row(tuple(x[j] for j in t),l)]
        if g: P[x]=g
print('charts of tapes with 3 rows',len(P))
for x in sorted(P): print(x,P[x])
