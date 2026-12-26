"""Outpost 17.  Leaves of kind <= K (jump <= K+1) go down without a bound, all others over at most m points.
Guess: read a word above a point of kind <= K as in ladder2, with Omega_(K+1) in place of Omega; below that psi_K, ..., psi_0 as
Buchholz.  python3 mixed.py N K m L S: order, normal form, and completeness for terms with <= S signs."""
import sys
sys.setrecursionlimit(20000)
import ladder
from ladder import par, jump, cmp, add, forest
K=0
def root(w,m):
    i=len(w)-1; j=jump(w,i); c=par(w,i); k=0
    if j>1:
        while (j<=K+1 or k<m) and par(w,c) is not None and jump(w,c)>=j: c=par(w,c); k+=1
    return c
ladder.root=root
from ladder2 import kinds
from onto import words
def OM(): return ((K+1,()),)
def wpow(Y): return ((K+1,Y[1:] if Y[0]==OM()[0] else Y),)
def start(j,r):
    Y=OM()*j
    for _ in range(r): Y=wpow(Y)
    return Y
def opow(k,u):
    """psi_k of a value u of level K, k <= K, in normal form: psi_k(psi_K(Z)) = psi_k(Z) for Z with letters Omega_(K+1)"""
    if not u or u[0][0]<K: return (k,u)
    Z=u[0][1]; big=tuple(s for s in Z if s[0]>K); c=Z[len(big):]
    return (k,big+(u if c else u[1:])) if big else (k,u)
def params(Y,o):
    for i,X in Y:
        if i==K: o.append((i,X))
        elif i>K: params(X,o)
    return o
def endv(Y,v):
    if not Y: return None
    A,x=Y[:-1],Y[-1]
    if x==v: return None if A and A[-1][0]<=K else add(A,OM())
    if x[0]<=K: return None
    X=endv(x[1],v)
    return None if X is None else A+((K+1,X),)
def nxt(t,Y):
    P=params(Y,[]); W=wpow(Y); base=t[0][1] if t and t[0][0]==K else ()
    if P:
        v=P[0]
        for x in P: v=x if cmp((x,),(v,))>0 else v
        if cmp((v,),t[:1])>0:
            if P.count(v)==1:
                D=endv(Y,v)
                if D is not None:
                    l=v[1][-1:]
                    if l and l[0][0]==K+1 and cmp(l,wpow(D))>=0: return (v,)
            base=v[1]
    return ((K,add(tuple(s for s in base if s[0]>K),W)),)
class M:
    def __init__(s,m): s.m=m; s.memo={}
    def low(s,i,R): return (opow(i,s.val(R)),)
    def val(s,L):
        if L in s.memo: return s.memo[L]
        t=()
        for q,(i,R) in enumerate(L):
            t=add(t,s.low(i,R)) if i<=K else nxt(t,s.Y(i-K,R,(),L[:q]))
        s.memo[L]=t; return t
    def Y(s,i,R,path,P):
        """m <= 1 only: path = () or ((kind-K, siblings),)"""
        assert s.m<=1
        r=s.m-len(path)
        if r==0:
            ka=min([i]+[k for k,_ in path])
            if i>ka or any(p[0]>K for p in R): return add(OM()*ka,s.val(R if s.m==0 else P+((i+K,R),)))
            return add(OM()*ka,s.val(R))
        Y=start(i,r)
        for q,(j,S) in enumerate(R):
            Y=add(Y,s.low(j,S) if j<=K else wpow(s.Y(j-K,S,path+((i,P),),R[:q])))
        return Y
def Gu(u,t,o):
    for i,X in t:
        if i>=u: o.append(X); Gu(u,X,o)
    return o
def nf1(s): return s[0]==K+1 or all(cmp(Y,s[1])<0 for Y in Gu(s[0],s[1],[]))
def allnf(t): return all(nf1(s) and allnf(s[1]) for s in t)
def terms(k,memo={}):
    if k==0: return [()]
    if k in memo: return memo[k]
    out=[]
    for a in range(1,k+1):
        for i in range(K+2):
            for X in terms(a-1):
                s=((i,X),)
                if not nf1((i,X)): continue
                out+=[s+R for R in terms(k-a) if not R or cmp(s,(R[0],))>=0]
    memo[k]=out; return out
def show(t):
    return "+".join("p%d(%s)"%(i,show(X)) if X else "W%d"%i if i else "1" for i,X in t)
if __name__=="__main__":
    N,K,m,L,S=[int(x) for x in sys.argv[1:]]
    # psi_0 of the value of the contents of the first letter
    M0=M(m); f=lambda w: M0.val(kinds(forest(w)))
    W=sorted(words(N,m,L)); V={}; nn=0
    for w in W: V[f(w)]=w; nn+=not allnf(f(w))
    bad=[(a,b) for a,b in zip(W,W[1:]) if cmp(f(a),f(b))>=0]
    top=f((0,N)); T=[t for k in range(1,S+1) for t in terms(k) if all(s[0]==0 for s in t) and cmp(t,top)<0]
    mi=[t for t in T if t not in V]
    print("N",N,"K",K,"m",m,"L",L,"words",len(W),"wrong",len(bad),bad[:1],"not normal",nn,"terms",len(T),"missing",len(mi),[show(t) for t in mi[:3]],"top",show(top))
