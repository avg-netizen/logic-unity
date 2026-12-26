# Bounds 0, 1 and 'u' (unlimited) in any order: values with Omega_{K+1}, K = number of u; t = the last u.  Order of the words, normal
# form of the values, all below psi_0(Omega_{K+1}^b).   python3 bounds2.py B-scratch u,0,1,.. L [S]    S: also terms with <= S signs
import sys
sys.dont_write_bytecode=True
sys.setrecursionlimit(20000)
sys.path.insert(0,sys.argv[1])
import mixed
from mixed import OM, wpow, opow, nxt, allnf, nf1, terms, show
from ladder import cmp, add, forest
from ladder2 import kinds
import bounds
class V:
    def __init__(s,m,N):
        s.m=m; s.memo={}; u=[i for i in m if m[i]=='u']; s.K=len(u); s.t=max(u,default=0); mixed.K=s.K; s.pure=u==list(range(1,s.K+1))
        s.n={i:sum(1 for x in u if x<=i) for i in range(N)}
    def ones(s,j): return sum(1 for l in range(s.t+1,j+1) if s.m[l]==1)
    def base(s,i):
        c=s.ones(i-1); e=0
        for l in range(s.t+1,i): e=0 if s.m[l]==1 else e+1
        return wpow(OM()*(c+1))*(1+e)
    def low(s,i,R):
        """entry of a point of kind i <= t"""
        if s.pure: return (opow(i,s.val(R)),)
        W=((s.K,()),); n=s.n[i]
        return (opow(s.K,add(W*(i+1),s.val(R) if n==s.K else (opow(n,s.val(R)),))),)
    def val(s,L):
        if L in s.memo: return s.memo[L]
        t=()
        for i,R in L: t=add(t,s.low(i,R)) if i<=s.t else nxt(t,s.Y(i,R))
        s.memo[L]=t; return t
    def Y(s,i,R):
        Y=s.base(i)
        for q,(j,S) in enumerate(R):
            if j<=s.t: Y=add(Y,s.low(j,S)); continue
            c=s.ones(min(i,j)); goes=s.m[j]==1 and j<=i
            v=s.inner(R[:q],j,S) if goes else s.val(R[:q+1])
            if c: Y=add(Y,wpow(add(OM()*c,v)))
            else: Y=tuple(x for x in Y if x[0]>s.K)+v
        return Y
    def inner(s,P,j,S):
        if any(l>s.t and s.ones(min(l,j)) for l,U in S): return s.val(P+((j,S),))
        return s.val(S)
if __name__=="__main__":
    b=[x if x=='u' else int(x) for x in sys.argv[2].split(',')]; L=int(sys.argv[3]); Sg=int(sys.argv[4]) if len(sys.argv)>4 else 0; N=len(b)+2
    m=dict(enumerate(b+[0],1)); E=V(m,N); ms={i:99 if x=='u' else x for i,x in m.items()}
    W=sorted(bounds.words(N,L,ms)); D={}
    def f(w):
        t=()
        for _,X in kinds(forest(w)): t=add(t,(opow(0,E.val(X)),))
        return t
    vals=[f(w) for w in W]
    bad=[(p,q) for p,q,x,y in zip(W,W[1:],vals,vals[1:]) if cmp(x,y)>=0]
    top=E.base(N-1); top=wpow(top)
    top=((0,top),)
    big=[w for w,v in zip(W,vals) if cmp(v,top)>=0]
    nn=sum(not allnf(v) for v in vals); out=""
    if Sg:
        H=set(vals); T=[t for k in range(1,Sg+1) for t in terms(k) if all(x[0]==0 for x in t) and cmp(t,top)<0]
        mi=[t for t in T if t not in H]; out="terms %d missing %d %s"%(len(T),len(mi),[show(t) for t in mi[:3]])
    print("bounds",b,"start",(0,N),"words",len(W),"wrong",len(bad),sorted(bad,key=lambda p:(max(map(len,p)),p))[:3],"not normal",nn,"above the size",len(big),big[:2],"size",show(top),out,flush=True)
