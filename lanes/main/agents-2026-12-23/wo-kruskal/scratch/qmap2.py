# The simpler map: a term (o,e) of a sum with rest r becomes f(Q o, E e, r). w^e*(n+1)+r becomes f(N n, E e, E r), N(k+1) = f(N k, c, c).
from qmap import *
@memo
def Nu(k): return C if k==0 else f(Nu(k-1),C,C)
@memo
def En2(a): return C if a==O else f(Nu(a[1]-1),En2(a[0]),En2(a[2]))
def make2(seed=g(C),rel=True,order=(0,1,2)):
    @memo
    def Sm(n,c):
        if not c: return C
        x=(Q(n,c[0][0]),En2(c[0][1]),Sm(n,c[1:]))
        return f(*(x[i] for i in order))
    @memo
    def Q(i,u):
        if u==S: return seed
        n,p,q,c=u
        x=f(Q(n,p),Q(n,q),Sm(n,c))
        for _ in range(n-i if rel else n): x=g(x)
        return x
    return lambda u:Q(0,u)
Q2=make2()
if __name__=='__main__':
    W=small(2,9)
    assert len(set(map(Q2,W)))==len(W)
    W2=W[:1500]; P=[(u,v) for u in W2 for v in W2]
    print('all pairs',len(P),'embedded, false:',run(Q2,P)[:2],flush=True)
    H=[move(0,p,q,list(zip([o],[e]))) for p in (S,W[3]) for q in (S,W[5]) for o in W[:12] for e in NOT]
    H=[u for u in H if u]; H=H+[up1(u) for u in H]
    print('exponents',len(H)**2,run(Q2,[(u,v) for u in H for v in H])[:2],flush=True)
    for s in range(2,5):
        random.seed(s)
        R=[rnd(0,3) for _ in range(3000)]
        P2=[(near(u),u) for u in R for _ in range(8)]+[(u,near(u)) for u in R for _ in range(8)]+[(near(near(u)),near(u)) for u in R for _ in range(8)]
        print('seed',s,'changed pairs',len(P2),'embedded, false:',run(Q2,P2),flush=True)
    for k,X in {'seed = c':make2(seed=C),'absolute stages':make2(rel=False),'move and sum of one form':make2(order=(0,2,1))}.items():
        print('control',k,run(X,P)[:2],run(X,P2)[:2],flush=True)
