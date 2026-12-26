"""Values from the rule, NOTE-7 section 2.  python3 ladder2.py N m L [L0]: standard words below (0,N) up to length L; order of values
against the order of words; pairs with a word longer than L0 are counted separately."""
import sys
from functools import lru_cache
sys.setrecursionlimit(20000)
from ladder import cmp, add, wpow, step, forest, OM, show, start
from onto import words
MARK='E'
def kinds(L): return tuple((j-1,kinds(S)) for j,S in L)
def lead(t): return t[:1]
def opow(u):
    if not u: return (0,())
    Z=u[0][1]; big=tuple(s for s in Z if s[0]==1); c=Z[len(big):]
    if not big: return (0,u)
    return (0,big+(u if c else u[1:]))
def params(Y,o):
    for i,X in Y:
        if i==0: o.append((i,X))
        else: params(X,o)
    return o
def endv(Y,v):
    """Y with Omega in place of v at the very end, or None"""
    if not Y: return None
    A,x=Y[:-1],Y[-1]
    if x==v: return None if A and A[-1][0]==0 else add(A,OM)
    if x[0]==0: return None
    X=endv(x[1],v)
    return None if X is None else A+((1,X),)
def nxt(t,Y):
    P=params(Y,[]); W=wpow(Y); base=t[0][1] if t else ()
    if P:
        v=P[0]
        for x in P: v=x if cmp((x,),(v,))>0 else v
        if cmp((v,),lead(t))>0:
            if P.count(v)==1:
                D=endv(Y,v)
                if D is not None:
                    l=v[1][-1:] 
                    if l and l[0][0]==1 and cmp(l,wpow(D))>=0: return (v,)
            base=v[1]
    return ((0,add(tuple(s for s in base if s[0]==1),W)),)
def has(L): return any(p[0]==MARK or has(p[1]) for p in L)
class M:
    def __init__(s,m): s.m=m; s.memo={}
    def val(s,L):
        if L in s.memo: return s.memo[L]
        t=()
        for q,(i,R) in enumerate(L):
            t=add(t,(opow(s.val(R)),)) if i==0 else nxt(t,s.Y(i,R,(),L[:q],None))
        s.memo[L]=t; return t
    def cut(s,path,P,E,l):
        """contents of p_l (l = 1..d), cut off after E"""
        X=P+(E,)
        for k,Q in reversed(path[l:]): X=Q+((k,X),)
        return X
    def Y(s,i,R,path,P,fx):
        """fx = (kind, v) of the held leaf in the current unfolding"""
        if i==MARK: i0=fx[0]; mark=True
        else: i0=i; mark=False
        d=len(path); r=s.m-d; ks=[k for k,_ in path]; ka=min([i0]+ks); held=i0>ka
        if r==0:
            Y=OM*ka
            if mark or has(R): return add(Y,fx[1])
            if held or any(p[0]!=0 for p in R):
                return add(Y,s.val(R if s.m==0 else s.cut(path,P,(i,R),1)))
            return add(Y,s.val(R))
        if not held: Y=start(i0,r)
        else:
            l=max(q for q in range(d) if ks[q]<i0)+1
            f=fx if mark else (i0,s.val(s.cut(path,P,(i0,()),1)))
            Y=s.Y(i0-1,s.cut(path,P,(MARK,()),l),path,P,f)
        for q,(j,S) in enumerate(R):
            Y=add(Y,(opow(s.val(S)),) if j==0 else wpow(s.Y(j,S,path+((i0,P),),R[:q],fx)))
        return Y
def value(w,m,memo={}):
    if m not in memo: memo[m]=M(m)
    return memo[m].val(kinds(forest(w)))
if __name__=="__main__":
    N,m,L=[int(x) for x in sys.argv[1:4]]; L0=int(sys.argv[4]) if len(sys.argv)>4 else 0
    W=sorted(words(N,m,L)); bad=[(a,b) for a,b in zip(W,W[1:]) if cmp(value(a,m),value(b,m))>=0]
    new=[p for p in bad if max(map(len,p))>L0]
    print("N",N,"m",m,"L",L,"words",len(W),"wrong",len(bad),"of these longer than",L0,":",len(new),min(new,key=lambda p:(max(map(len,p)),p)) if new else "")
