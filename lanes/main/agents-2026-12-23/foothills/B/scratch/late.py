"""Values for m >= 2, jumps <= 2 (kinds 0, 1).  Idea: a countable number v deep inside is the value of the contents of p_1 *with all that
follows*, not cut off.  python3 late.py N m L K: order, normal form, double values, completeness (terms <= K signs), cofinality."""
import sys
sys.setrecursionlimit(100000)
from ladder import cmp, add, wpow, step, forest, OM, show
from ladder2 import kinds, opow, nxt
from onto import words, terms, allnf
LEAF=(1,())
def sub(Y,v):
    """Y[v] for Y of cofinality Omega: Omega at the very end becomes v"""
    A,x=Y[:-1],Y[-1]
    if x==OM[0]: return add(A,v)
    assert x[0]==1, show(Y)
    return A+((1,sub(x[1],v)),)
class V:
    def __init__(s,m): s.m=m; s.mA={}; s.mE={}
    def A(s,G):
        """contents of a point of kind 0"""
        if G not in s.mA:
            if not G: s.mA[G]=()
            else:
                t=s.A(G[:-1]); i,X=G[-1]
                s.mA[G]=add(t,(opow(s.A(X)),)) if i==0 else nxt(t,s.e(1,(),X))
        return s.mA[G]
    def e(s,d,path,C):
        """exponent of the contents C of the d-th point of kind 1; path = contents of the points before, up to the way taken"""
        k=(d,path,C)
        if k not in s.mE: s.mE[k]=s.e1(d,path,C)
        return s.mE[k]
    def e1(s,d,path,C):
        if d<s.m:
            Y=OM
            for q,(i,X) in enumerate(C):
                Y=add(Y,(opow(s.A(X)),) if i==0 else wpow(s.e(d+1,path+(C[:q],),X)))
            return Y
        # the same contents seen from the contents of p_1; there a leaf at the end of a child means p_1, here the ground
        f=lambda D: s.e(d-1,path[1:],D)
        q=max([q for q,(i,U) in enumerate(C) if i==1 and U and U[-1]==LEAF],default=None)
        if q is None: return f(C)
        T=C[q+1:]
        if all(i==0 for i,_ in T):
            X=C
            for Q in reversed(path): X=Q+((1,X),)
            return sub(f(C[:q+1]),s.A(X))
        if T[0]==LEAF: return f(C[:q+1]+T[1:])
        return f(C)
def value(w,m,memo={}):
    if m not in memo: memo[m]=V(m)
    return memo[m].A(kinds(forest(w)))
if __name__=="__main__":
    N,m,L,K=[int(x) for x in sys.argv[1:5]]
    W=sorted(words(N,m,L)); f={}; err=0; first=None
    for w in W: f[w]=value(w,m)
    bad=[(a,b) for a,b in zip(W,W[1:]) if cmp(f[a],f[b])>=0]
    nn=[w for w in W if not allnf(f[w])]
    key=lambda p:(max(map(len,p)),p)
    print("N",N,"m",m,"L",L,"words",len(W),"wrong",len(bad),"not normal",len(nn),"double",len(W)-len(set(f.values())))
    for a,b in sorted(bad,key=key)[:4]: print("  ",a,b,"|",show(f[a]),"|",show(f[b]))
    for w in nn[:3]: print("  nn",w,show(f[w]))
    if K:
        top=value((0,N),m); S=set(f.values())
        T=[t for k in range(1,K+1) for t in terms(k) if all(s[0]==0 for s in t) and cmp(t,top)<0]; mi=[t for t in T if t not in S]
        print("   terms",len(T),"missing",len(mi),[show(t) for t in mi[:5]],"top",show(top))
