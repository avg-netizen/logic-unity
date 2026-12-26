# How far must one look? Published pairs against Cantor normal forms with the usual sequences.
# Ordinals < eps0: tuples of exponents, non-increasing. Tuple comparison is the order of ordinals.
import sys, itertools, collections
sys.setrecursionlimit(10000)
from functools import lru_cache
def add(a,b):
    if not b: return a
    return tuple(x for x in a if x>=b[0])+b
def w(e): return (e,)
def lim(a): return bool(a) and a[-1]!=()
@lru_cache(None)
def fs(a,j):   # a limit; w^(b+1)[j]=w^b*j, w^l[j]=w^(l[j])
    g,e=a[:-1],a[-1]
    if e[-1]==(): return g+(e[:-1],)*j
    return g+(fs(e,j),)
def look(lam,seq,cap=60):
    """least p with x[p]>lam[0], then least q with an entry of lam in [x[p],x[q]]"""
    p=0
    while not seq(p)>fs(lam,0):
        p+=1
        if p>cap: return None
    j=0
    while fs(lam,j)<seq(p): j+=1
    q=p
    while seq(q)<fs(lam,j):
        q+=1
        if q>cap: return None
    return p,q
# worms: last letter a; t = longest end with letters >=a; h t a -> h (t a-1)^(n+1)
@lru_cache(None)
def O(x):
    if not x: return ()
    if 0 in x:
        i=len(x)-1-x[::-1].index(0)
        return add(add(O(x[:i]),((),)),O(x[i+1:]))
    return w(O(tuple(c-1 for c in x)))
def worm(x,n):
    a=x[-1]; y=x[:-1]
    if a==0: return y
    i=len(y)
    while i>0 and y[i-1]>=a: i-=1
    return y[:i]+(y[i:]+(a-1,))*(n+1)
# ordered trees, rightmost head; copies at the grandparent: n+1 copies
@lru_cache(None)
def R(t):
    r=()
    for c in t: r=add(r,w(R(c)))
    return r
def hyd(t,n):
    v=t[-1]
    if v==(): return t[:-1]
    if v[-1]==(): return t[:-1]+(v[:-1],)*(n+1)
    return t[:-1]+(hyd(v,n),)
# Goodstein: (b,N) -> base b+1+m, minus 1
@lru_cache(None)
def G(b,N):
    if N==0: return ()
    r=();e=0;ds=[]
    while N: N,d=divmod(N,b); ds.append((e,d)); e+=1
    for e,d in reversed(ds): r+=(G(b,e),)*d
    return r
@lru_cache(None)
def pred(a,B,full=False):  # (value in base B) minus 1, as normal form: digits <B; only the first two exponents are kept unless full
    g,e=a[:-1],a[-1]
    out=g; k=0
    while e!=() and (full or k<2):
        e=pred(e,B,full); out=out+(e,)*(B-1); k+=1
    return out
def up(b,B,N):  # hereditary change of base
    r=0;e=0
    while N: N,d=divmod(N,b); r+=d*B**up(b,B,e); e+=1
    return r
def trees(n):
    if n==0: return [()]
    if n in trees.m: return trees.m[n]
    r=[]
    for k in range(1,n+1):
        for a in trees(n-k):
            for v in trees(k-1): r.append(a+(v,))
    trees.m[n]=r; return r
trees.m={}
def nf(t,f): pass
def run(name,items,rank,step,size,normal):
    T=collections.defaultdict(lambda:[0,0,0,None]); C=collections.Counter(); bad=0
    for x in items:
        l=rank(x)
        if not lim(l): continue
        s=lambda n:rank(step(x,n))
        r=look(l,s)
        # the entries stay below and rise
        assert all(s(n)<s(n+1)<l for n in range(3)),x
        if r is None: bad+=1; continue
        N=normal(x); k=(size(x),N); t=T[k]; t[0]+=1; t[1]=max(t[1],r[0])
        if r[1]>t[2]: t[2]=r[1]; t[3]=x
        C[(N,r)]+=1
    print(name,'beyond cap',bad)
    for k in sorted(T): print('  size',k[0],'normal' if k[1] else 'other ','count',T[k][0],'max p',T[k][1],'max q',T[k][2],T[k][3])
    print('  pairs (normal,(p,q)):',sorted(C.items())[:14],flush=True)
def wnormal(x):  # no block is swallowed: rank of x is the sum without loss
    if not x: return True
    bl=[];c=[]
    for a in x+(0,):
        if a==0: bl.append(tuple(c)); c=[]
        else: c.append(a-1)
    return all(wnormal(b) for b in bl) and all(O(bl[i])>=O(bl[i+1]) for i in range(len(bl)-1))
def tnormal(t): return all(tnormal(c) for c in t) and all(R(t[i])>=R(t[i+1]) for i in range(len(t)-1))
if __name__=='__main__':
    L=int(sys.argv[1]) if len(sys.argv)>1 else 6
    run('worms, letters 0..3',[x for n in range(1,L+1) for x in itertools.product(range(4),repeat=n)],O,worm,len,wnormal)
    run('trees',[t for n in range(1,L+3) for t in trees(n)],R,hyd,lambda t:str(t).count('(')-1,tnormal)
    good=[(b,N) for b in range(2,6) for N in range(1,3000)]
    # check of the formula for the step
    def gs(x,n): return (x[0]+1+n,x[1])
    for b in range(2,5):
        for N in range(1,30 if b==2 else 27):
            if b==2 and N>=16: continue
            for B in range(b+1,b+3): assert G(B,up(b,B,N)-1)==pred(G(b,N),B,True),(b,N,B)
    print('step of Goodstein checked on numbers',flush=True)
    T=collections.Counter()
    for b,N in good:
        l=G(b,N)
        if not lim(l): continue
        s=lambda n:pred(l,b+1+n)
        assert all(s(n)<s(n+1)<l for n in range(3))
        T[(b,look(l,s))]+=1
    print('Goodstein',sorted(T.items()))
