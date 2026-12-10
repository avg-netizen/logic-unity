"""Load an altlp candidate, trim the dead states (rows of unreachable, then columns of
non-co-reachable, as OpusC.trimRC), isolate state i, report violations.  Usage: check.py file d i"""
import numpy as np, sys
sys.argv += []
exec(open('altlp.py').read().split('# variable slots')[0].replace("d = int(sys.argv[1]); I = int(sys.argv[2]); seed = int(sys.argv[3])","d=int(sys.argv[2]); I=int(sys.argv[3]); seed=0"))
Aslots = [(s,0,k) for s in SY for k in range(1,n) if not (s=='R' and k!=Lst)]
Bslots = [(s,k,Lst) for s in SY for k in range(1,Lst) if s!='L']
C=np.load(sys.argv[1],allow_pickle=True).item()
M={s:np.zeros((n,n)) for s in SY}
for s in SY: M[s][0,0]=1; M[s][Lst,Lst]=1
for (s,k,l),v in C['F'].items(): M[s][k,l]=v
for (s,k,l),v in zip(Aslots,C['a']): M[s][k,l]=v
for (s,k,l),v in zip(Bslots,C['b']): M[s][k,l]=v
def supp(M): return sum((M[s]>1e-12).astype(int) for s in SY)>0
def reach(M):
    S=supp(M); R={0}; ch=True
    while ch:
        ch=False
        for a in list(R):
            for b in range(n):
                if S[a,b] and b not in R: R.add(b); ch=True
    return R
def coreach(M):
    S=supp(M); R={Lst}; ch=True
    while ch:
        ch=False
        for b in list(R):
            for a in range(n):
                if S[a,b] and a not in R: R.add(a); ch=True
    return R
print('min gap', gaps(M).min())
R=reach(M); T={s:M[s].copy() for s in SY}
for s in SY:
    for a in range(n):
        if a not in R: T[s][a,:]=0
CR=coreach(T)
for s in SY:
    for b in range(n):
        if b not in CR: T[s][:,b]=0
print('reach',R,'coreach',CR,'trimmed min gap',gaps(T).min())
G=gaps(isolate(T,I))
for k,(nm,_,_) in enumerate(RULES):
    for a in range(n):
        for b in range(n):
            if G[k,a,b] < -1e-9: print('  isolated violation',nm,(a,b),G[k,a,b])
print('(0,L) gaps trimmed:',np.round(gaps(T)[:,0,Lst],6))
np.set_printoptions(precision=4,suppress=True)
for s in SY: print(s); print(T[s])
