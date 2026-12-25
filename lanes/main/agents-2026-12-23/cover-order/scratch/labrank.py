"""Point 2, upper side, step 2: the binary trees E (exponents), ordered by the rule ls of kruskal-sizes, are ranked below phi(omega,0).
Objects: a set with a value (an ordinal) and quot(t) = (object for the part without t, map of elements).  Test: along bad sequences the values go down and the maps never fail."""
import sys, os, random
from functools import lru_cache, cmp_to_key
sys.setrecursionlimit(100000)
memo=lru_cache(maxsize=None)
# ordinals below phi(omega,0): tuples of terms, non-increasing; term ('w',o) = w^o or ('p',m,o) = phi_m(o), m>=1
Z=()
@memo
def ct(a,b):
    if a==b: return 0
    if a[0]=='w' and b[0]=='w': return co(a[1],b[1])
    if a[0]=='w': return co(a[1],(b,)) or 0
    if b[0]=='w': return -ct(b,a)
    if a[1]==b[1]: return co(a[2],b[2])
    if a[1]<b[1]: return co(a[2],(b,)) or -1*0
    return -ct(b,a)
@memo
def co(x,y):
    for a,b in zip(x,y):
        c=ct(a,b)
        if c: return c
    return (len(x)>len(y))-(len(x)<len(y))
def oadd(*xs): return tuple(sorted((t for x in xs for t in x),key=cmp_to_key(ct),reverse=True))    # natural sum
def w(o): return o if len(o)==1 and o[0][0]=='p' else (('w',o),)
def phi(m,o): return o if len(o)==1 and o[0][0]=='p' and o[0][1]>m else (('p',m,o),)
ONE=w(Z); OM=w(ONE)
TOP='top'                                              # phi(omega,0)
def lt(a,b): return a!=TOP and (b==TOP or co(a,b)<0)
# trees and the rule
@memo
def rd(t): return 0 if t is None else 1+rd(t[1])
@memo
def fp(P,m,Q,n): return m<=n and ls(P,Q) or inn(P,m,Q)
@memo
def inn(P,m,Q): return Q is not None and (fp(P,m,Q[0],rd(Q[1])) or inn(P,m,Q[1]))
@memo
def ls(s,t):
    if s is None: return True
    if t is None: return False
    return ls(s,t[0]) or ls(s,t[1]) or ls(s[1],t[1]) and fp(s[0],rd(s[1]),t[0],rd(t[1]))
ident=lambda x:x
# generic objects
class Emp:
    val=Z
    def has(s,x): return False
class Unit:
    val=ONE
    def has(s,x): return x=='*'
    def quot(s,x): return Emp(),None
class Nat:                                              # numbers below n, n=None: all
    def __init__(s,n): s.n=n; s.val=OM if n is None else ONE*n
    def has(s,x): return s.n is None or x<s.n
    def quot(s,x): return Nat(x),ident
class Sum:
    def __init__(s,xs): s.xs=xs; s.val=oadd(*[x.val for x in xs])
    def has(s,e): return s.xs[e[0]].has(e[1])
    def quot(s,e):
        i,x=e; q,en=s.xs[i].quot(x); return Sum(s.xs[:i]+[q]+s.xs[i+1:]),(lambda f:(f[0],en(f[1])) if f[0]==i else f)
class Prod:
    def __init__(s,xs): s.xs=xs; s.val=w(oadd(*[x.val for x in xs]))   # w^(sum of the values)
    def has(s,e): return all(x.has(a) for x,a in zip(s.xs,e))
    def quot(s,e):
        qs=[x.quot(a) for x,a in zip(s.xs,e)]
        S=Sum([Prod(s.xs[:i]+[qs[i][0]]+s.xs[i+1:]) for i in range(len(qs))])
        def en(f):
            for i,(q,m) in enumerate(qs):
                if m is not None and not s.xs[i].le(e[i],f[i]): return (i,f[:i]+(m(f[i]),)+f[i+1:])
            raise Exception('not in the quotient')
        return S,en
class Star:                                             # words: value phi_1(o+1)
    def __init__(s,x): s.x=x; s.val=phi(1,oadd(x.val,ONE))
    def has(s,e): return all(map(s.x.has,e))
    def quot(s,e):
        qs=[s.x.quot(a) for a in e]
        S=Sum([Prod([y for i in range(j) for y in (Star(qs[i][0]),s.x)]+[Star(qs[j][0])]) for j in range(len(e))])
        def en(f):
            out=[]; j=0; cur=[]
            for a in f:
                if j>=len(e): raise Exception('word contains e')
                if s.x.le(e[j],a): out+=[tuple(cur),a]; cur=[]; j+=1
                else: cur.append(qs[j][1](a))
            if j>=len(e): raise Exception('word contains e')
            return (j,tuple(out)+(tuple(cur),))
        return S,en
# orders of codes
Emp.le=lambda s,a,b: False
Unit.le=lambda s,a,b: True
Nat.le=lambda s,a,b: a<=b
Sum.le=lambda s,a,b: a[0]==b[0] and s.xs[a[0]].le(a[1],b[1])
Prod.le=lambda s,a,b: all(x.le(p,q) for x,p,q in zip(s.xs,a,b))
def hig(le,u,v):
    i=0
    for y in v:
        if i<len(u) and le(u[i],y): i+=1
    return i==len(u)
Star.le=lambda s,a,b: hig(s.x.le,a,b)
# tree sets
class View:                                             # a set of trees, given with a code in another object
    def __init__(s,has,obj,enc): s.has=has; s.obj=obj; s.enc=enc; s.val=obj.val
    def le(s,a,b): return ls(a,b)
    def quot(s,t):
        q,m=s.obj.quot(s.enc(t)); return View((lambda x:s.has(x) and not ls(t,x)),q,(lambda x:m(s.enc(x)))),ident
class SF:                                               # nodes K(P,b): rd b < m: P free; m <= rd b < m+len(mid): P in mid[rd b - m]; else P in tail.   m=None: all trees
    def __init__(s,m,mid=(),tail=None):
        s.m=m; s.mid=list(mid); s.tail=tail
        s.val=TOP if m is None else phi(m+2,oadd(*([w(a.val) for a in s.mid]+[w(oadd(tail.val,ONE))])))
        s.h={}
    def F(s,d): return None if s.m is None or d<s.m else s.mid[d-s.m] if d-s.m<len(s.mid) else s.tail
    def has(s,x):
        if x is None: return True
        if x not in s.h:
            f=s.F(rd(x[1])); s.h[x]=(f is None or f.has(x[0])) and s.has(x[0]) and s.has(x[1])
        return s.h[x]
    def le(s,a,b): return ls(a,b)
    def quot(s,t):
        if t is None: return Emp(),None
        C=s.cut(t); B=s.quot(t[1])[0]
        Lab=Sum([Unit(),Prod([B,Nat(None)])]) ; X=Star(Prod([Lab,Star(C)]))
        def enc(x):
            path=[]
            while x is not None:
                Q,b=x
                if B.has(b): path.append(('I',b)); x=Q
                else: path.append(('II',Q)); x=b
            bl=[[(0,'*'),[]]]
            for k,a in reversed(path):
                if k=='I': bl.append([(1,(a,rd(a))),[]])
                else:
                    assert C.has(a),'argument not in S_F-prime'
                    bl[-1][1].append(a)
            return tuple((l,tuple(q)) for l,q in bl)
        return View((lambda x:s.has(x) and not ls(t,x)),X,enc),ident
    def cut(s,t):                                       # S_F' : no node K(Q1,q) with t1 <= Q1 and rd q >= rd t2
        t1,r=t[0],rd(t[1]); sub=lambda A: A.quot(t1)[0] if A.has(t1) else A
        if s.m is None: C=SF(r,[],s.quot(t1)[0])
        elif r<s.m: C=SF(r,[s.quot(t1)[0]]*(s.m-r)+[sub(a) for a in s.mid],sub(s.tail))
        else:
            mid=s.mid+[s.tail]*max(0,r-s.m-len(s.mid)); C=SF(s.m,mid[:r-s.m]+[sub(a) for a in mid[r-s.m:]],sub(s.tail))
        assert lt(C.val,s.val),'S_F-prime not smaller'
        return C
def rt(rng,n):
    if n<=0: return None
    k=rng.randrange(n); return (rt(rng,k),rt(rng,n-1-k))
def grow(rng,n): 
    t=None
    for _ in range(n): t=(t,rt(rng,rng.choice([0,0,1,2]))) if rng.random()<.5 else (rt(rng,rng.choice([0,0,1,2])),t)
    return t
def test(rounds,seed,N=7,L=6):
    st=bad=pr=lost=0; mx=0
    for r in range(rounds):
        rng=random.Random(seed+r); X=SF(None); seq=[]
        pool=[grow(rng,rng.randint(1,N)) if rng.random()<.5 else rt(rng,rng.randint(1,N)) for _ in range(120)]
        for _ in range(L):
            c=[x for x in pool if not any(ls(s,x) for s in seq)]
            if not c: break
            t=max(rng.sample(c,min(3,len(c))),key=rd) if rng.random()<.6 else rng.choice(c)
            Y=X.quot(t)[0]; st+=1; bad+=not lt(Y.val,X.val); seq.append(t); X=Y
            for x in pool[:40]:
                if not any(ls(s,x) for s in seq):
                    pr+=1
                    if isinstance(X,View): X.enc(x)
        mx=max(mx,len(seq))
        # order of codes => ls
        if len(seq)>1:
            Y=SF(None).quot(seq[0])[0]; el=[x for x in pool if Y.has(x)][:40]; cs=[Y.enc(x) for x in el]
            for x,a in zip(el,cs):
                for y,b in zip(el,cs):
                    if Y.obj.le(a,b): lost+=not ls(x,y)
    return 'steps',st,'not down',bad,'elements coded',pr,'code order without ls',lost,'longest',mx
if __name__=='__main__':
    print(*test(int(sys.argv[1]),int(sys.argv[2])),flush=True)
