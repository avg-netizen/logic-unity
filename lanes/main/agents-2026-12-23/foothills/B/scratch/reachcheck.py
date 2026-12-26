"""Are the calls of RoadFootReachMono (forests, rule Bd) the calls on words, for bounds that depend on the kind?  Also the word 0 1 4
under a rule that may pass over points of smaller kind."""
import random
from blocks import call,ks
from ladder import par
INF=99
def tree(w):
    k=ks(w)
    def go(i,b):
        o=[]
        while i<len(w) and w[i]>b:
            S,j=go(i+1,w[i]); o.append((k[i],S)); i=j
        return tuple(o),i
    return go(0,-1)[0]
def plug(C,X):
    for P,k in C: X=P+((k,X),)
    return X
def fcall(Z,n,m):
    C=[]; X=Z
    while True:
        S,(k,Y)=X[:-1],X[-1]
        if not Y: break
        C.insert(0,(S,k)); X=Y
    if k==0:
        if not C: return S
        (P,j),B=C[0],C[1:]
        return plug(B,P+((j,S),)*(n+1))
    q=0
    while q<len(C) and C[q][1]>=k and q<m[k]: q+=1
    A=C[:q]; X=S
    for _ in range(n): X=S+((k-1,plug(A,X)),)
    return plug(C,X)
if __name__=="__main__":
    random.seed(3); N=0
    while N<200000:
        m=[0]+[random.choice((0,1,2,INF)) for _ in range(6)]; w=[0]
        for _ in range(random.randint(1,9)): w.append(random.randint(0,w[-1]+5))
        w=tuple(w); n=random.randint(0,3)
        if max(ks(w))>6: continue
        i=ks(w)[-1]
        got=call(w,n+1,lambda j:False,m[i])
        # call() has one bound for all kinds, here the one of the last leaf
        assert tree(got)==fcall(tree(w),n,m),(w,n,m); N+=1
    print("calls compared",N)
