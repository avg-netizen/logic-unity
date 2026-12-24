# For a set 0=x0<x1<...: all integer sets of the same type of differences are the solutions of a linear system; minimize each coordinate.
import random,sys,numpy as np
from scipy.optimize import milp,LinearConstraint,Bounds
random.seed(int(sys.argv[1])); n=int(sys.argv[2]); M=int(sys.argv[3]); T=int(sys.argv[4])
P=[(i,j) for i in range(n) for j in range(i+1,n)]
def sysm(x,coarse):
    A=[];lo=[];hi=[]
    def row(p,q):
        r=np.zeros(n); r[p[1]]+=1;r[p[0]]-=1;r[q[1]]-=1;r[q[0]]+=1; return r
    d=lambda p:x[p[1]]-x[p[0]]
    if not coarse:
        S=sorted(P,key=d)
        for p,q in zip(S,S[1:]):
            A.append(row(q,p)); e=d(q)==d(p); lo.append(0 if e else 1); hi.append(0 if e else np.inf)
        A.append(row(S[0],(0,0))); lo.append(1); hi.append(np.inf)
    else:
        for i in range(n-1): A.append(row((i,i+1),(0,0))); lo.append(1); hi.append(np.inf)
        for p in P:
            for q in P:
                if p!=q and p[0]<=q[0] and p[1]<=q[1]:
                    A.append(row(q,p))
                    if d(p)<=d(q): lo.append(0);hi.append(np.inf)
                    else: lo.append(-np.inf);hi.append(-1)
    return np.array(A),np.array(lo),np.array(hi)
def mins(x,coarse,ub=None):
    A,lo,hi=sysm(x,coarse); m=[0]; sols=[]
    b=Bounds(np.zeros(n),np.array([0]+[10*M]*(n-1)))
    for i in range(1,n):
        c=np.zeros(n);c[i]=1
        r=milp(c,constraints=LinearConstraint(A,lo,hi),bounds=b,integrality=np.ones(n))
        s=np.rint(r.x).astype(int); sols.append(tuple(s)); m.append(int(s[i]))
    y=A@np.array(m); ok=all((y>=lo)&(y<=hi))
    return ok,m,sols
best={}
for t in range(T):
    x=[0]+sorted(random.sample(range(1,M+1),n-1))
    for co in (False,True):
        ok,m,s=mins(x,co)
        if not ok:
            k=max(max(q) for q in s)
            if co not in best or k<best[co][0]: best[co]=(k,x,m,sorted(set(s))); print('coarse' if co else 'fine',best[co]); sys.stdout.flush()
print('done',n,M,T)
