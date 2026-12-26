# Outpost 6 (a): words -> terms of nested collapses, directly, without values.
#   python3 wordterm.py B-scratch K N L         all reached words from (0,N), length <= L: kinds 1..K without bound, the others m = 0
#   python3 wordterm.py B-scratch set:2 N L     only kind 2 without bound
# Top system: c(x,y), x < y, smaller argument first; above it g_1, g_2, ... with the greater argument first. Below it th_i.
# Code of the contents X of a point (top = greatest unlimited kind): children of kind k <= top have entries e = c(point k, code of
# their contents, collapsed down to level n(k) = number of unlimited kinds <= k); they form a list c(e_r, ... c(e_1, c(o, e_1)));
# each block of children of a kind > top is g(what stands before, list of the block); entries behind it that are >= s = what stands before: c(s, their list). For the first letter: collapsed to level 0.
import sys, functools
sys.dont_write_bytecode=True
sys.setrecursionlimit(20000)
sys.path.insert(0,sys.argv[1])
from ladder import par, jump, forest
def step(w,n,U):
    i=len(w)-1; a=w[-1]
    if a==0: return w[:-1]
    c=par(w,i); j=jump(w,i)
    if j>1 and j-1 in U:
        while par(w,c) is not None and jump(w,c)>=j: c=par(w,c)
    t=w[c:-1]; d=a-1-w[c]
    return w[:c]+sum((tuple(x+q*d for x in t) for q in range(n)),())
def std(x,N,U):
    w=(0,N)
    while w>x:
        if w[-1]==0: w=w[:-1]
        else:
            n=1
            while True:
                y=step(w,n,U)
                if y[:len(x)]>=x or len(y)>2*len(x)+60: break
                n+=1
            w=y[:len(x)+1] if y[:len(x)]>=x else y
        if w<x: return False
    return w==x
def words(N,L,U):
    lay=[(0,)]; al=[(0,)]
    for r in range(L-1):
        lay=[w+(a,) for w in lay for a in range(0,w[-1]+N) if w+(a,)<(0,N) and std(w+(a,),N,U)]
        al+=lay
    return al
class T:
    """terms: ('p',k) points; ('c',lev,q,x,y) constructor number q (0: smaller first, else greater first), x < y; ('t',i,z) = th_i(z)"""
    def __init__(s): s.memo={}; s.sm={}
    def lev(s,t): return 0 if t[0]=='p' else t[1]
    def sup(s,t,i):
        if s.lev(t)<=i: return (t,)
        k=(t,i)
        if k not in s.sm: s.sm[k]=s.sup(t[2],i) if t[0]=='t' else s.sup(t[3],i)+s.sup(t[4],i)
        return s.sm[k]
    def args(s,t): return t[3:] if t[0]=='c' else s.sup(t[2],t[1])
    def cmp(s,p,q):
        if p==q: return 0
        a,b=s.lev(p),s.lev(q)
        if a!=b: return -1 if a<b else 1
        if p[0]=='p' or q[0]=='p':
            if p[0]==q[0]: return -1 if p[1]<q[1] else 1
            return -1 if p[0]=='p' else 1
        if (p,q) in s.memo: return s.memo[p,q]
        if p[0]!=q[0]: c=-1 if p[0]=='t' else 1          # th_i below c on one level (does not occur here)
        elif p[0]=='c':
            c=(p[2]>q[2])-(p[2]<q[2])
            if not c:
                x,y=p[3:],q[3:]
                if p[2]: x,y=x[::-1],y[::-1]
                c=s.cmp(x[0],y[0]) or s.cmp(x[1],y[1])
        else: c=s.cmp(p[2],q[2])
        if c<0: r=-1 if all(s.cmp(x,q)<0 for x in s.args(p)) else 1
        else: r=1 if all(s.cmp(x,p)<0 for x in s.args(q)) else -1
        s.memo[p,q]=r; s.memo[q,p]=-r
        return r
S=T(); O=('p',0); P1=('p',1)
def mk(K,q,x,y):
    c=S.cmp(x,y); assert c, ("equal",x,y)
    return ('c',K,q)+((x,y) if c<0 else (y,x))
def kinds(L): return tuple((j-1,kinds(X)) for j,X in L)
@functools.lru_cache(None)
def code(X,K,U):
    """code of the contents X of a point; U: the unlimited kinds, K = their number"""
    s=None; i=0
    top=max(U,default=0); grp=lambda k: 0 if k<=top else k
    def lst(E,I=None):
        for e in E: I=mk(K,0,e,I if I else mk(K,0,O,e))
        return I
    while i<len(X):
        k=grp(X[i][0]); j=i; E=[]
        while j<len(X) and grp(X[j][0])==k:
            e=low(X[j][1],K,U,sum(1 for z in U if z<=X[j][0])); E.append(e if k or not top else mk(K,0,('p',X[j][0]+1),e)); j+=1
        i=j
        if k: s=mk(K,k-top,s or O,lst(E))
        elif not s: s=lst(E)
        else:                                  # after a block of higher kind: first the entries >= s as one list, then the others
            q=0
            while q<len(E) and S.cmp(E[q],s)>=0: q+=1
            if q: s=mk(K,0,s,lst(E[:q]))
            s=lst(E[q:],s)
    return s or mk(K,0,O,P1)
def low(Y,K,U,i):
    t=code(Y,K,U)
    for l in range(K-1,i-1,-1): t=('t',l,t)
    return t
def term(w,K,U): return low(kinds(forest(w)),K,U,0)
if __name__=="__main__":
    a=sys.argv[2]; N,L=int(sys.argv[3]),int(sys.argv[4])
    U=(int(a[4:]),) if a[:4]=="set:" else tuple(range(1,int(a)+1)); K=len(U)
    W=sorted(words(N,L,U)); V=[term(w,K,U) for w in W]
    bad=[(x,y) for x,y,p,q in zip(W,W[1:],V,V[1:]) if S.cmp(p,q)>=0]
    print("unlimited",U,"start",(0,N),"length <=",L,"words",len(W),"order wrong",len(bad),sorted(bad,key=lambda p:max(map(len,p)))[:3],flush=True)
