# Mixed bounds 0 and 1: values from the rule (NOTE.md, section 5).   python3 bounds.py B-scratch m1,m2,.. L S
#   start 0 N with N-2 = number of bounds; words with <= L letters: order; terms with <= S signs below the size: all hit?
import sys
sys.dont_write_bytecode=True
sys.setrecursionlimit(20000)
sys.path.insert(0,sys.argv[1])
from ladder import par, jump, forest, cmp, add, wpow, OM, show
from ladder2 import opow, nxt, kinds
from onto import terms, allnf
def step(w,n,m):
    i=len(w)-1; a=w[-1]
    if a==0: return w[:-1]
    c=par(w,i); j=jump(w,i); q=0; b=m[j-1] if j>1 else 0
    while q<b and par(w,c) is not None and jump(w,c)>=j: c=par(w,c); q+=1
    t=w[c:-1]; d=a-1-w[c]
    return w[:c]+sum((tuple(x+q*d for x in t) for q in range(n)),())
def std(x,N,m):
    w=(0,N)
    while w>x:
        if w[-1]==0: w=w[:-1]
        else:
            n=1
            while True:
                y=step(w,n,m)
                if y[:len(x)]>=x or len(y)>2*len(x)+60: break
                n+=1
            w=y[:len(x)+1] if y[:len(x)]>=x else y
        if w<x: return False
    return w==x
def words(N,L,m):
    lay=[(0,)]; al=[(0,)]
    for r in range(L-1):
        lay=[w+(a,) for w in lay for a in range(0,w[-1]+N) if w+(a,)<(0,N) and std(w+(a,),N,m)]
        al+=lay
    return al
def big(Y): return tuple(s for s in Y if s[0]==1)
class V:
    def __init__(s,m): s.m=m; s.memo={}     # m[i], i>=1
    def ones(s,j): return sum(1 for l in range(1,j+1) if s.m[l]==1)
    def base(s,i):                          # Omega * b, b from the kinds < i
        c=s.ones(i-1); e=0
        for l in range(1,i): e=0 if s.m[l]==1 else e+1
        return wpow(OM*(c+1))*(1+e)
    def val(s,L):
        if L in s.memo: return s.memo[L]
        t=()
        for i,R in L: t=add(t,(opow(s.val(R)),)) if i==0 else nxt(t,s.Y(i,R))
        s.memo[L]=t; return t
    def Y(s,i,R):
        Y=s.base(i)
        for q,(j,S) in enumerate(R):
            if j==0: Y=add(Y,(opow(s.val(S)),)); continue
            c=s.ones(min(i,j)); goes=s.m[j]==1 and j<=i
            if goes: v=s.inner(R[:q],j,S)
            else: v=s.val(R[:q+1])
            if c: Y=add(Y,wpow(add(OM*c,v)))
            else: Y=big(Y)+v
        return Y
    def inner(s,P,j,S):
        """the countable part of a point (j,S) in E, P before it, whose leaf would pass E"""
        x=max([y+1 for y,(l,U) in enumerate(S) if s.ones(min(l,j))],default=0)
        if x: return s.val(P+((j,S),))      # some leaf in S, perhaps after lowering, copies the contents of E
        return s.val(S)                      # else only the own contents
if __name__=="__main__":
    b=[int(x) for x in sys.argv[2].split(',')]; L,K=int(sys.argv[3]),int(sys.argv[4]); N=len(b)+2
    m=dict(enumerate(b+[0],1)); E=V(m); f=lambda w:E.val(kinds(forest(w)))
    W=sorted(words(N,L,m)); vals=[f(w) for w in W]; D={}
    for w,v in zip(W,vals): D.setdefault(v,w)
    bad=[(p,q) for p,q,x,y in zip(W,W[1:],vals,vals[1:]) if cmp(x,y)>=0]

    # first letter 0: the word is the contents of the ground
    big1=[w for w,v in zip(W,vals) if cmp(v,(( 0,wpow(E.base(N-1))),))>=0]
    T=[t for k in range(1,K+1) for t in terms(k) if all(s[0]==0 for s in t) and cmp(t,((0,wpow(E.base(N-1))),))<0]
    # value of a word is that of the contents of its first letter as an exponent: psi_0
    g=lambda w: E.val(kinds(forest(w)))
    mi=[t for t in T if t not in D]
    print("bounds",b,"start",(0,N),"words",len(W),"wrong",len(bad),sorted(bad,key=lambda p:(max(map(len,p)),p))[:3],"not normal",sum(not allnf(v) for v in vals),"above the size",len(big1),big1[:2],"terms",len(T),"missing",len(mi),[show(t) for t in mi[:3]],"size p0(",show(wpow(E.base(N-1))),")",flush=True)
