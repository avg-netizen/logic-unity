import sys; sys.path.insert(0,'.')
from small import *
# Prop. 1.1 of the paper ([9], structure R_1): lh(a)=a+lh(r1)+...+lh(rm), r's = ANF of the last exponent of a<e0
from functools import lru_cache
@lru_cache(None)
def lh(a):
    r=a
    for p in log(a[-1:]): r=add(r,lh((p,)))
    return r
A={0:[Z]};P={}
for n in range(1,13):
    P[n]=[((0,x),) for x in A[n-1]]
    A[n]=[]
    for k in range(1,n+1):
        for p in P[k]:
            for x in A[n-k]:
                if not x or cmpp(p[0],x[0])>=0: A[n].append(p+x)
X=[x for n in A for x in A[n] if x and lt(x,e0)]
bad=[x for x in X if wall(x)!=lh(kap((),x))]
print('indices below e0:',len(X),'wall(x)=lh_R1(kappa(x)) fails:',len(bad))
