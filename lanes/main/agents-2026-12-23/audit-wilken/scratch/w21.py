"""Wilken 2021 (arXiv 1710.01870v5), printed definitions, below 1^infinity.
Written from the paper's text, not from the Lean files.
An ordinal is a weakly decreasing tuple of principals; a principal is (i, xi) = theta_i(xi), base 1.
Relativised theta^t is computed on absolute ordinals: for G < level(t),
  theta^t(G+r) = theta(G+t+r) (G>0),  = omega^(t+r) with the epsilon shift (G=0)."""
import sys
from functools import lru_cache, cmp_to_key
sys.setrecursionlimit(100000)
Z=()
ONE=((0,Z),)
def Om(i): return ((i,Z),)
@lru_cache(None)
def cmpp(p,q):
    if p==q: return 0
    if p[0]!=q[0]: return -1 if p[0]<q[0] else 1
    i=p[0]; c=cmp(p[1],q[1])
    if c<0:
        s=star(i,p[1]); return -1 if cmp(s,(q,))<0 else 1
    return -cmpp(q,p)
@lru_cache(None)
def cmp(a,b):
    for p,q in zip(a,b):
        c=cmpp(p,q)
        if c: return c
    return (len(a)>len(b))-(len(a)<len(b))
def lt(a,b): return cmp(a,b)<0
def le(a,b): return cmp(a,b)<=0
def mx(l):
    r=Z
    for x in l:
        if lt(r,x): r=x
    return r
@lru_cache(None)
def star(i,x):
    return mx([ (p,) if p[0]==i else star(i,p[1]) for p in x if p[0]>=i ])
def add(a,b):
    if not b: return a
    n=len(a)
    while n and cmpp(a[n-1],b[0])<0: n-=1
    return a[:n]+b
def S(*l):
    r=Z
    for x in l: r=add(r,x)
    return r
def nat(n): return ONE*n
def left(a,b):      # -a+b for a<=b
    assert le(a,b)
    n=0
    while n<len(a) and n<len(b) and a[n]==b[n]: n+=1
    return b[n:]
def lead(x): return x[0][0]
def iseps(x): return len(x)==1 and x!=ONE and (x[0][1]==Z or x[0][1][0][0]>x[0][0])
def isP(x): return len(x)==1
def split(i,x):     # Omega_{i+1}-part and rest
    n=0
    while n<len(x) and x[n][0]>i: n+=1
    return x[:n],x[n:]
def finpart(x):
    n=len(x)
    while n and x[n-1]==ONE[0]: n-=1
    return x[:n],len(x)-n
def log(x):         # exact log of a principal
    if iseps(x): return x
    i,e=x[0]
    l,k=finpart(e)
    if iseps(l) and lt(Om(i) if i else Z,l): e=add(e,ONE)
    return add(Om(i),e) if i else e
def exp(e):
    if e==Z: return ONE
    if iseps(e): return e
    i=lead(e); r=left(Om(i),e) if i else e
    l,k=finpart(r)
    if k and iseps(l) and lt(Om(i) if i else Z,l): r=r[:-1]
    x=((i,r),)
    assert log(x)==e,(e,x)
    return x
W=exp(ONE)
def mulp(a,p):      # a * principal p
    if p==ONE: return a
    if not a: return Z
    return exp(add(log(a[:1]),log(p)))
def mul(a,b):
    r=Z
    for p in b: r=add(r,mulp(a,(p,)))
    return r
def div(p,a):       # (1/a)*p for principals, a divides p
    return exp(left(log(a),log(p)))
def logend(x): return log(x[-1:]) if x else Z
def limsplit(x): return finpart(x)
def isM(x): return isP(x) and x!=ONE and isP(log(x))
def mnf(p): return [exp((q,)) for q in log(p)] if p!=ONE else [ONE]
def prod(l):
    r=ONE
    for p in l: r=mulp(r,p)
    return r
def th(x): return ((0,x),)
# ---------- relativised system T_t ; t=ONE is the base system
def thr(t,x):
    if t==ONE: return th(x)
    G,r=split(0,x)
    if not G:
        l,k=finpart(r)
        if iseps(l) and lt(t,l): r=add(r,ONE)
        return exp(add(t,r))
    assert lt(G,split(0,t[0][1])[0]),('level',t,x)
    return th(add(G,add(t,r) if lt(star(0,G),t) else r))   # no offset if a coefficient of G is >= t
def arg(t,b):       # b principal, t<=b<t^+ : the x with theta^t(x)=b
    if t==ONE: return b[0][1]
    assert le(t,b)
    if b==t: return Z
    if not iseps(b):
        r=left(t,log(b)); l,k=finpart(r)
        if k and iseps(l) and lt(t,l): r=r[:-1]
    else:
        G,e=split(0,b[0][1]); r=add(G,left(t,e) if lt(star(0,G),t) else e)
    assert thr(t,r)==b,(t,b,r)
    return r
def subs(t,b,acc):  # all theta^t-subterms of b (>=t)
    if b in acc: return
    acc.add(b)
    def walk(x):
        for p in x:
            if p[0]==0:
                if le(t,(p,)): subs(t,(p,),acc)
            else: walk(p[1])
    walk(arg(t,b))
@lru_cache(None)
def loc(t,a):
    if a==t: return (t,)
    acc=set(); subs(t,a,acc)
    r=[t]
    while r[-1]!=a:
        c=[(arg(t,b),b) for b in acc if lt(r[-1],b)]
        m=c[0]
        for x in c[1:]:
            if lt(m[0],x[0]): m=x
        r.append(m[1])
    return tuple(r)
def issup(t,D,e):   # Lemma 2.30: e = sup theta^t(D+s), s<e
    if not iseps(e) or le(e,t): return False
    return lt(D,split(0,arg(t,e))[0]) and lt(startau(t,D),e)
def startau(t,D):
    def walk(x):
        r=Z
        for p in x:
            if p[0]==0:
                if le(t,(p,)): r=mx([r,(p,)])
            else: r=mx([r,walk(p[1])])
        return r
    return walk(D)
def issupi(i,D,e):  # level i>=1
    if not iseps(e) or le(e,Om(i)): return False
    return lt(D,split(i,e[0][1])[0]) and lt(star(i,D),e)
def bar(t,a):
    x=arg(t,a); D,e=split(0,x)
    if e:
        e0=e[-1:]; e1=e[:-1]
        if e0==ONE or (e1 and not issup(t,D,e1)): return thr(t,add(D,e1))
    return loc(t,a)[-2]
def chi(t,x):       # Definition 3.3
    if le(x,t): return 1 if x==t else 0
    if len(x)>1: return chi(t,x[-1:])
    i=x[0][0]
    a=arg(t,x) if i==0 else x[0][1]
    D,e=split(i,a)
    sup=issup(t,D,e) if i==0 else issupi(i,D,e)
    return chi(t,D) if (sup or logend(e)==Z) else chi(t,a)
def iota(al,x):     # into T_al, as absolute ordinals: theta_{k+1} -> theta_k, theta_0:=theta^al
    r=Z
    for p in x:
        if p[0]==0:
            assert lt((p,),al),('iota',al,x); r=add(r,(p,))
        else:
            z=iota(al,p[1])
            r=add(r,thr(al,z) if p[0]==1 else ((p[0]-1,z),))
    return r
def level(t,a): return split(0,arg(t,a))
def divOm(D): return S(*[exp(left(Om(1),log((p,)))) for p in D])
@lru_cache(None)
def mu(a,t=ONE):    # Definition 3.6
    l,k=limsplit(divOm(level(t,a)[0]))
    x=iota(a,l)
    return exp(S(x,nat(chi(a,x)),nat(k)))
def zeta(t,a):
    D,e=level(t,a)
    return Z if issup(t,D,e) else logend(e)
def lam(a,t=ONE):   # Definition 2.45
    D,_=level(t,a)
    return add(iota(a,D),zeta(t,a)) if D else zeta(t,a)
def rho(t,a):       # Definition 3.11
    l,k=limsplit(logend(a))
    return mul(t,add(l,nat(max(0,k-chi(t,l)))))
# ---------- tracking sequences, Definitions 3.19, 3.20
@lru_cache(None)
def ts(t,a):
    if isM(a) and lt(t,a):
        L=loc(t,a)
        for i in range(len(L)-2,0,-1):
            if le(a,mu(L[i],t)): return ts(t,L[i])+(a,)
        return (a,)
    tw=exp(mul(log(t),W)) if t!=ONE else ONE
    if le(a,tw): return (a,)
    p=bar(t,a); assert lt(p,a) and le(t,p),(t,a,p)
    b=div(a,p); s=ts(t,p); n=len(s)
    if iseps(s[-1]) and lt(s[-2] if n>1 else t,s[-1]) and le(b,mu(s[-1],t)): return s+(b,)
    def cand(x): return ts(x,b) if lt(x,b) else (mulp(x,b),)
    for j in range(n-1,0,-1):
        v=cand(s[j])
        if le(v[0],mu(s[j-1],t)): return s[:j]+v
    return cand(s[0])
# ---------- evaluation, Definitions 3.28, 3.33-3.35
def mts(g,b):       # printed Definition 3.28
    L=loc(g,b)
    for i in range(len(L)-1):
        if lt(L[i],b) and le(b,mu(L[i])): return mts(g,L[i])+(b,)
    return (g,)
def covers(g,b):    # all mu-coverings from g to b along the localization
    L=loc(g,b); out=[]
    def go(i,s):
        if i==len(L)-1: out.append(tuple(s)); return
        for j in range(i+1,len(L)):
            if le(L[j],mu(L[i])): go(j,s+[L[j]])
    go(0,[g]); return out
def lexlt(s,u):
    for x,y in zip(s,u):
        c=cmp(x,y)
        if c: return c<0
    return len(s)<len(u)
def lexcov(g,b):    # the repair of A-R1204: lexicographically greatest covering
    c=covers(g,b)
    if not c: return (g,)
    m=c[0]
    for x in c: 
        if lexlt(m,x): m=x
    return m
def sk(b,g):
    r=[g]; prev=ONE
    while iseps(r[-1]) and lt(prev,r[-1]) and le(b,mu(r[-1])):
        f=[x for x in mnf(mu(r[-1])) if le(b,x)]
        prev=r[-1]; r.append(prod(f))
    return tuple(r)
def h(b,al,g,cov):
    if lt(g,b):
        m=cov(g,b); assert m[-1]==b,('cover',g,b)
        eta=m[:-2]; e=m[-2]
        return al+eta+sk(b,e)
    if le(b,mu(g)): return al+sk(b,g)
    return al+(g,)
def o(s,cov=mts,memo={}):
    k=(s,cov)
    if k in memo: return memo[k]
    al,b=s[:-1],s[-1]; f=mnf(b); n=len(al)
    last=al[-1] if al else ONE
    if al and le(f[0],last): r=mulp(o(al,cov),b)
    elif iseps(f[0]) and lt(last,f[0]) and len(f)>1 and le(f[1],mu(f[0])):
        r=mulp(o(h(f[1],al,f[0],cov),cov),prod(f[1:]))
    else:
        g=[ts(al[i-1] if i else ONE,al[i]) for i in range(n)]
        g.append((b,) if le(b,last) else ts(last,f[0]))
        c=[i for i in range(n+1) if len(g[i])>1]
        r=b if not c else mulp(o(h(f[0],al[:c[-1]],g[c[-1]][-2],cov),cov),b)
    memo[k]=r; return r
# ---------- kappa, dp, nu: Definitions 3.37, 3.43, 3.44 (al = reference sequence below 1^inf)
def cutseq(al,b):
    n=len(al)
    while n and le(b,al[n-1]): n-=1
    return al[:n]
def kap(al,b,cov=lexcov):
    if b==Z: return Z
    if len(b)>1:
        g,d=b[:-1],b[-1:]
        return S(kap(al,g,cov),dp(al,g,cov),kap(al,d,cov))
    g=cutseq(al,b); f=mnf(b)
    if g and f[0]==g[-1] and len(f)>1: return mulp(o(g,cov),prod(f[1:]))
    return o(g+(b,),cov)
def dp(al,b,cov=lexcov):
    if b==Z or b==ONE or (al and b==al[-1]): return Z
    if len(b)>1: return dp(al,b[-1:],cov)
    last=al[-1] if al else ONE
    if al and lt(b,last): return dp(al[:-1],b,cov)
    if not iseps(b):
        l=left(log(last),log(b)) if al else log(b)
        r=Z
        for q in l: r=S(r,kap(al,(q,),cov),dp(al,(q,),cov))
        return r
    g=al+(b,); l=lam(b)
    return S(nu(g,mu(b),cov),kap(g,l,cov),dp(g,l,cov))
def nu(al,b,cov=lexcov):
    a=al[-1]
    if b==Z: return o(al,cov)
    if len(b)==1 and b!=ONE: return o(al+(b,),cov)
    g,d=b[:-1],b[-1:]
    r=rho(a,g) if g else Z
    q=S(nu(al,g,cov),kap(al,r,cov),dp(al,r,cov))
    if d==ONE: return add(q,o(al,cov) if chi(a,g)==0 else Z)
    return add(q,nu(al,d,cov))
def wall(b,cov=lexcov): return add(kap((),b,cov),dp((),b,cov))
# ---------- printing
def show(x,names={}):
    if x in names: return names[x]
    if x==Z: return '0'
    out=[]; i=0
    while i<len(x):
        j=i
        while j<len(x) and x[j]==x[i]: j+=1
        n=j-i; p=(x[i],)
        if p==ONE: out.append(str(n))
        else:
            if p in names: s=names[p]
            elif p==W: s='w'
            elif p[0][1]==Z: s='O%d'%p[0][0]
            elif iseps(p): s='th%s(%s)'%(p[0][0] or '',show(p[0][1],names))
            else: s='w^(%s)'%show(log(p),names)
            out.append(s+('*%d'%n if n>1 else ''))
        i=j
    return '+'.join(out)
