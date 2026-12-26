# One unlimited kind t; bounds 0 and 1 below and above it: values as ordinals (nested.py), counted on after all parts of lower level,
# so there is no question of normal form.   python3 bounds3.py B-scratch 1,u,1 L [asLIST]   or .. 1,u,1 rnd count maxlength seed
import sys, functools
sys.dont_write_bytecode=True
sys.path.insert(0,sys.argv[1])
import nested as Q
from nested import Om, om, add, mul, nxt, cmpO, nat, OL, PL, lvP, Z, n1, mkO, show
import bounds, wordterm as T
from ladder import forest
from swallow2 import sample
O1,O2=Om(1),Om(2); big=om(om(add(O1,n1)))
mx=lambda a,b:a if cmpO(a,b)>=0 else b
@functools.lru_cache(None)
def part(x,i):
    """greatest part of level <= i inside x"""
    r=Z; L=OL[x]
    for q,(p,m) in enumerate(L):
        if lvP(p)<=i: r=mx(r,mkO(L[q:])); break
        a=PL[p]
        if a[0]=='w': r=mx(r,part(a[1],i))
        elif a[0]=='E': r=mx(r,part(a[2],i))
    return r
class Val:
    def __init__(s,b):
        s.t=next(i for i,x in enumerate(b,1) if x=='u'); s.m=dict(enumerate(b,1)); s.memo={}
    def ones(s,j,above):
        lo,hi=(s.t+1,j) if above else (1,min(j,s.t-1))
        return sum(1 for l in range(lo,hi+1) if s.m[l]==1)
    def C(s,L):
        if L not in s.memo:
            g=s.lst(L,0,None); s.memo[L]=nxt(0,g,part(g,0))
        return s.memo[L]
    def lst(s,X,k,ctx):
        """contents X of a point of kind k; ctx: what its parent holds before it, None if the parent is the ground (or k = 0)"""
        x=Z
        for q,(j,U) in enumerate(X):
            if j>s.t and (k==0 or k>=s.t):
                Y=s.Y(j,U,None if k==0 else X[:q]); x=nxt(1,Y,mx(x,part(Y,1))); continue
            e=s.entry(X,q,k,ctx)
            x=add(x,e[1])
            if e[0]: break
        return x
    def entry(s,X,q,k,ctx):
        j,U=X[q]
        if j==0: return 0,om(add(O1,s.C(U)))
        if k==0: return 0,om(add(mul(big,nat(j)),s.lst(U,j,None)))
        if j==s.t and k>=s.t: return 0,om(add(big,s.lst(U,j,X[:q])))
        c=s.ones(min(j,k),False)
        if ctx is not None:
            if c: return 1,om(add(O1,s.C(ctx+((k,X),))))
            return 0,om(add(O1,s.C(X[:q+1])))
        goes=s.m[j]==1 and j<=k and not any(l>0 and s.ones(min(l,j),False) for l,_ in U)
        v=s.C(U) if goes else s.C(X[:q+1])
        if j<=k and any(l>k for l,_ in X[:q]): v=add(s.C(X[:q+1]),v)
        return 0,om(add(mul(O1,nat(c+1)),v))
    def base(s,i):
        c=s.ones(i-1,True); e=0
        for l in range(s.t+1,i): e=0 if s.m[l]==1 else e+1
        return mul(om(mul(O2,nat(c+1))),nat(1+e))
    def Y(s,k,R,ctx):
        y=s.base(k); stop=False
        for q,(j,U) in enumerate(R):
            if j<=s.t:
                e=s.entry(R,q,k,ctx); y=add(y,e[1])
                if e[0]: break
                continue
            c=s.ones(min(j,k),True)
            if s.m[j]==1 and j<=k: v=s.G(R[:q]+((j,U),)) if any(l>s.t and s.ones(min(l,j),True) for l,_ in U) else s.G(U)
            else: v=s.G(R[:q+1])
            y=add(y,om(add(mul(O2,nat(c)),v)) if c else v)
        return y
    def G(s,X): return s.lst(X,0,None)
if __name__=="__main__":
    a=sys.argv; b=[x if x=='u' else int(x) for x in a[2].split(',')]; N=len(b)+2
    m={i:99 if x=='u' else x for i,x in enumerate(b+[0],1)}; m2=m
    if a[-1][:2]=='as': m2={i:99 if x=='u' else int(x) for i,x in enumerate(a[-1][2:].split(',')+['0'],1)}; a=a[:-1]
    W=sorted(sample(N,m2,*map(int,a[4:7])) if a[3]=='rnd' else bounds.words(N,int(a[3]),m2))
    M=Val(b); V=[M.C(T.kinds(forest(w))) for w in W]
    bad=sorted([(x,y) for x,y,p,q in zip(W,W[1:],V,V[1:]) if cmpO(p,q)>=0],key=lambda p:(max(map(len,p)),p))
    M.m[N-1]=0; top=M.base(N-1); g=nxt(1,top,Z); size=nxt(0,g,Z)
    print("values",a[2],"words of",m2,"number",len(W),"longest",max(map(len,W)),"wrong",len(bad),bad[:3],"above the size",sum(cmpO(v,size)>=0 for v in V),"size",show(size),flush=True)
