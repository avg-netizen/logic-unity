# Names with phi: ordinals < Gamma_0 as tuples of blocks (i,a) = phi_i(a), a < phi_i(a), blocks non-increasing.
import itertools, random, collections, sys
from functools import lru_cache, cmp_to_key
sys.setrecursionlimit(20000)
Z=()
@lru_cache(None)
def cb(x,y):  # blocks
    (i,a),(j,b)=x,y
    c=cmp(i,j)
    if c==0: return cmp(a,b)
    return cmp(a,(y,)) if c<0 else cmp((x,),b)
@lru_cache(None)
def cmp(a,b):
    for x,y in zip(a,b):
        c=cb(x,y)
        if c: return c
    return (len(a)>len(b))-(len(a)<len(b))
def lt(a,b): return cmp(a,b)<0
def add(a,b):
    if not b: return a
    return tuple(x for x in a if cb(x,b[0])>=0)+b
def phi(i,a):
    if len(a)==1 and lt(i,a[0][0]): return a
    return ((i,a),)
one=((Z,Z),); om=((Z,one),)
def fin(n): return ((Z,Z),)*n
def sub(m,l):  # l = m + result
    k=0
    while k<len(m) and k<len(l) and m[k]==l[k]: k+=1
    assert k==len(m) or (k<len(l) and cb(m[k],l[k])<0),'m>l'
    return l[k:]
def m1(y): return y[1:] if y and y[0]==(Z,Z) else y    # -1+y
def exp(block): return block[1] if block[0]==Z else (block,)   # block = w^exp
# worms with ordinal letters
@lru_cache(None)
def E(l,x):
    if x==Z: return Z
    for bl in reversed(l):
        d=exp(bl); x=phi(Z,x) if d==Z else phi(d,m1(x))
    return x
key=cmp_to_key(cmp)
def split(x):
    i=len(x)
    while i>0 and x[i-1]!=Z: i-=1
    return x[:i],x[i:]          # u0 | y
@lru_cache(None)
def O(x):
    if not x: return Z
    p,y=split(x)
    if not y: return add(O(p[:-1]),one)
    m=min(y,key=key)
    return add(O(p),E(m,O(tuple(sub(m,l) for l in y))))
stat=collections.Counter()
@lru_cache(None)
def f(x):   # by maps inside the system: rest, index, argument
    if not x: return Z
    p,y=split(x)
    if not y: return add(f(p[:-1]),one)
    m=min(y,key=key); w1=(m[0],)      # first power of w in m
    a=tuple(sub(w1,l) for l in y); d=exp(m[0])
    r=f(a); stat['own argument' if phi(d,m1(r) if d!=Z else r)==r else 'normal']+=1
    return add(f(p),phi(d,m1(r) if d!=Z else r))
def nadd(M): return tuple(sorted(M,key=cmp_to_key(cb),reverse=True))
if __name__=='__main__':
    w2=add(om,om); ww=((Z,fin(2)),); e0=((one,Z),)
    L=[Z,one,fin(2),om,add(om,one),w2,ww,e0]
    n=c=0
    for k in range(1,5):
        for x in itertools.product(L,repeat=k):
            n+=1; r=O(x); assert f(x)==r
            a=x[-1]
            if a==Z: assert lt(O(x[:-1]),r); continue
            i=len(x)-1
            while i>0 and cmp(x[i-1],a)>=0: i-=1
            h,t=x[:i],x[i:-1]; prev=None
            for b in [b for b in L if lt(b,a)]:
                for q in (1,2,3):
                    s=O(h+(t+(b,))*q); c+=1
                    assert lt(s,r) and (prev is None or lt(prev,s)),(x,b,q)
                    prev=s
    print('worms with letters 0,1,2,w,w+1,w2,w^2,e0:',n,'calls',c,dict(stat))
    print('1 w :',O((one,om)),' 0 w :',O((Z,om)))
    # Goodstein with Ackermann functions: A_a(k,b); normal form by sandwiching; o(m)=phi'_a(b)+c, phi' without fixed points
    CAP=10**9
    @lru_cache(None)
    def A(k,a,b):   # min(value,CAP)
        if b==-1: return 1
        if a==0: return min(k**b,CAP) if b<40 else CAP
        if b>=5: return CAP   # A_1(2,2) is already far beyond
        v=A(k,a,b-1)
        for _ in range(k):
            if v>=CAP: return CAP
            v=A(k,a-1,v)
        return v
    @lru_cache(None)
    def nform(k,m):
        v=0
        while True:
            a=0
            while A(k,a+1,v)<=m: a+=1
            b=v
            while A(k,a,b+1)<=m: b+=1
            v=A(k,a,b)
            if A(k,0,v)>m: return a,b,m-v
    def phif(i,b):  # fixed point free
        # b = phi_j(c)+n with j>i a fixed point of phi_i: shift by one
        t=b
        while t and t[-1]==(Z,Z): t=t[:-1]
        if len(t)==1 and lt(i,t[0][0]): b=add(b,one)
        return phi(i,b)
    @lru_cache(None)
    def o(k,m):
        if m==0: return Z
        a,b,c=nform(k,m); assert max(a,b,c)<m
        return add(phif(o(k,a),o(k,b)),o(k,c))
    for k,top in ((2,3000),(3,3000),(4,3000)):
        assert all(lt(o(k,m),o(k,m+1)) for m in range(top)),k
        print('Ackermann base',k,'numbers <',top,'order kept; o(16)=',o(k,16) if k==2 else '')
    for m in (4,5,16,17,2**16-1,2**16,2**16+1): print('  ',m,nform(2,m))
    # trees, any head: natural sums; conditions 1-3 of nat_rank
    from far import trees, add as add0, w
    @lru_cache(None)
    def R(t): return tuple(sorted((R(c) for c in t),reverse=True))   # exponents, natural sum
    def cuts(t,n):  # (index of block, new blocks)
        for i,c in enumerate(t):
            if c==(): yield i,()
            else:
                for j,s in cuts(c,n):
                    pass
                for j in range(len(c)):
                    if c[j]==(): yield i,(c[:j]+c[j+1:],)*(n+1)
                for j,s in cuts2(c,n): yield i,(s,)
    def cuts2(c,n):  # cuts inside c that are not at its root: c -> c'
        for j,d in enumerate(c):
            for i in range(len(d)):
                if d[i]==(): yield j,c[:j]+(d[:i]+d[i+1:],)*(n+1)+c[j+1:]
            for i,s in cuts2(d,n): yield j,c[:j]+(s,)+c[j+1:]
    def calls(c,n):
        for i,s in cuts(c,n): yield c[:i]+s+c[i+1:]
    k=0
    for size in range(1,9):
        for t in trees(size):
            r=R(t)
            for n in range(3):
                C=list(cuts(t,n))
                for i,s in C:
                    k+=1
                    y=t[:i]+s+t[i+1:]
                    assert R(y)<r and all(R(d)<R(t[i]) for d in s)
                for i,c in enumerate(t):
                    if c==(): continue
                    big=[s for m in range(n,n+3) for j,s in cuts(t,m) if j==i]
                    for v in calls(c,n):
                        assert any(sum(R(d)>=R(v) for d in s)>=n+1 or any(R(d)>R(v) for d in s) for s in big)
    print('trees, any head, <= 8 nodes: cuts',k)
