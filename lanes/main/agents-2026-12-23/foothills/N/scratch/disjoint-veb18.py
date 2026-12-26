# Disjoint tables: each kind of point is passed by at most one kind of leaf, no loop. Values with one collapse, one reading of a row for each kind.
# usage: disjoint-size.py TABLE VARIANT N runs ; TABLE e.g. 1:1,2:2,3:0 (leaf:kind passed); kinds 0..max leaf
import sys, random
from functools import lru_cache, cmp_to_key
sys.setrecursionlimit(1000000)
P={int(a):int(b) for a,b in (x.split(':') for x in sys.argv[1].split(','))}; VAR=sys.argv[2]
N=max(P); KS=range(N+1); E_={b:a for a,b in P.items()}      # E_[k]: the leaf that passes kind k
MK={k:E_[k]-1 for k in E_}                                   # MK[j]: the kind that a leaf passing kind j becomes
# countable: ('w',v)=w^v, ('0',a)=theta(a); uncountable: ('V',a,b)=phi_a(O+b), a = 0,1,2,... (phi_0 = w^)
CLS={'w':0,'0':0,'V':1}
@lru_cache(None)
def cp(a,b):
    if a==b: return 0
    if CLS[a[0]]!=CLS[b[0]]: return -1 if CLS[a[0]]<CLS[b[0]] else 1
    if a[0]=='V':
        if a[1]==b[1]: return ct(a[2],b[2])
        if a[1]>b[1]: return -cp(b,a)
        return -1 if ct(a[2],(b,))<0 else 1
    if a[0]==b[0]:
        c=ct(a[1],b[1])
        if a[0]=='w' or c==0: return c
        if c>0: return -cp(b,a)
        return -1 if all(ct(p,(b,))<0 for p in K(a[1])) else 1
    if a[0]=='w': return -1 if ct(a[1],(b,))<0 else 1
    return -cp(b,a)
@lru_cache(None)
def ct(a,b):
    for x,y in zip(a,b):
        c=cp(x,y)
        if c: return c
    return (len(a)>len(b))-(len(a)<len(b))
def add(a,b): return tuple(sorted(a+b,key=cmp_to_key(cp),reverse=True))
def mx(S):
    m=()
    for t in S:
        if ct(t,m)>0: m=t
    return m
@lru_cache(None)
def K(b):
    r=set(); s=()
    for p in b:
        if CLS[p[0]]==0: s+=(p,)
        else: r|=K(p[2])
    if s: r.add(s)
    return frozenset(r)
ONE=('w',())
def V(a,b):            # phi_a(O+b), argument moved by 1 at the fixed points and their finite successors: strictly increasing in b
    if b and b[0][0]=='V' and b[0][1]>a and all(p==ONE for p in b[1:]): b=b+(ONE,)
    return (('V',a,b),)
def pw(x): return ((('w',x),) if not any(CLS[p[0]] for p in x) else V(0,x)) if not(len(x)==1 and x[0][0]=='0') else x     # w^x
def unc(r): return tuple(p for p in r if CLS[p[0]])
@lru_cache(None)
def ind(j,s):          # where the next phi_j starts after s
    m=()
    for p in s:
        if p[0]!='V': continue
        t=p[2] if p[1]==j else (p,) if p[1]>j else ind(j,p[2])
        if ct(t,m)>0: m=t
    return m
def clo(k): return k if k in E_ else N
UPK={i:MK[i] for i in MK if MK[i]>i}
TOP=set(UPK.values())
def known(j,X,q):
    if not q: return False
    u=unc(R(j,X,q)); return j in TOP and bool(u) and ct(u,q)<=0
def cutk(S,q):         # without the known points right of the last direct leaf that passes a lower kind
    n=max([0]+[i+1 for i,(l,X) in enumerate(S) if any(l>t for t in TOP)])
    return S[:n]+tuple(p for p in S[n:] if not known(p[0],p[1],q))
def new_(S,q,j=None):  # known points count short only to the right of the last place from which a leaf can still get out
    if j in UPK: return cutk(S,q)
    if j is not None and any(j>m for m in TOP): return S
    n=0
    for i,(l,X) in enumerate(S):
        if any(l>UPK[a] or (l==a and deep(a,X)) for a in UPK): n=i+1
    return S[:n]+cutk(S[n:],q)
@lru_cache(None)
def Mi(j,k,S,q): return mx(ind(j,R(m,S if m==k else new_(S,q,j),q)) for m in KS)
def short(S,q): return mx(tk(p[0],None,S[:n],p[1],q) for n,p in enumerate(S) if known(p[0],p[1],q))      # the greatest collapse of a known point
@lru_cache(None)
def low_(k,S,q,kn=False): return mx([short(S,q)]+[t for m in KS for t in K(R(m,S if m==k and not kn else new_(S,q),q))])
@lru_cache(None)
def deep(i,X): return any(j>MK[i] or (j==i and deep(i,Y)) for j,Y in X)     # does a leaf that passes kind i stand where it can get out?
def front(j,k,S,X,q): return S if k!=j and deep(j,X) else cutk(S,q)
def qin(S,j,q): return () if j not in E_ else mx((unc(R(UPK[j],S,q)),q)) if j in UPK else q
@lru_cache(None)
def own(j,k,S,X,q):    # the point in the reading of its own kind
    b=Mi(j,k,S,q)
    if j in UPK: b=mx((b,unc(R(UPK[j],front(j,k,S,X,q),q))))
    return V(j,add(b,pw(R(clo(j),X,qin(S,j,q)))))
@lru_cache(None)
def tt(j,k,S,X,q): return (('0',add(add(own(j,k,S,X,q),unc(R(UPK[j],front(j,k,S,X,q),q)) if j in UPK else ()),mx([low_(k,S,q)]+(list(K(R(UPK[j],front(j,k,S,X,q),q))) if j in UPK else [])))),)      # its collapse
OM=(('V',0,()),)
@lru_cache(None)
def tk(j,k,S,X,q): return (('0',add(add(V(j,add(unc(Mi(j,k,S,q)),OM)),V(0,R(clo(j),X,q))),low_(k,S,q,True))),)            # collapse of a point whose contents are known outside
@lru_cache(None)
def el(j,k,S,X,q):
    if j==k: return own(j,k,S,X,q)
    if known(j,X,q): t=tk(j,k,S,X,q); return t if j<k else V(j,add(Mi(j,k,S,q),pw(t)))
    return tt(j,k,S,X,q) if j<k else own(j,k,S,X,q)
@lru_cache(None)
def R(k,r,q=()):
    s=()
    for n,(j,X) in enumerate(r): s=add(s,el(j,k,r[:n],X,q))
    return s
def v(X): return (('0',R(N,X)),)
def path(r):
    c=[]
    while r[-1][1]: c.append((r[:-1],r[-1][0])); r=r[-1][1]
    return c,r[:-1],r[-1][0]
def plug(c,X):
    for S,k in reversed(c): X=S+((k,X),)
    return X
def calls(r,ns):
    c,S,i=path(r)
    if i==0:
        if not c: yield S; return
        Q,j=c[-1]
        for n in ns: yield plug(c[:-1],Q+((j,S),)*(n+1))
        return
    a=len(c)
    while a and c[a-1][1]==P.get(i): a-=1
    for n in ns:
        X=S
        for _ in range(n): X=S+((i-1,plug(c[a:],X)),)
        yield plug(c,X)
def show(r): return ''.join(str(k)+('('+show(X)+')' if X else '') for k,X in r)
@lru_cache(None)
def forests(n):
    if n==0: return ((),)
    return tuple(p+((k,X),) for m in range(n) for p in forests(m) for X in forests(n-1-m) for k in KS)
def size(r): return sum(1+size(X) for _,X in r)
def rnd(n):
    r=()
    while n:
        m=random.randint(1,n); r+=((random.choice(list(KS)+[N]),rnd(m-1)),); n-=m
    return r
if __name__=='__main__':
    M=int(sys.argv[3]); bad=tot=0; ex=[]
    for n in range(1,M+1):
        for r in forests(n):
            for y in calls(r,(0,1,2,3)):
                tot+=1
                if ct(v(y),v(r))>=0: bad+=1; ex.append((r,y))
        print(sys.argv[1],VAR,'size',n,'forests',len(forests(n)),'calls so far',tot,'not falling',bad,flush=True)
        if bad: break
    for r,y in ex[:8]: print('  ',show(r),'->',show(y))
    random.seed(1); tot=bad=0; ex=[]; leaf=((N,()),)
    st=[leaf+((2,()),)*m+leaf for m in range(5)]
    for q in range(int(sys.argv[4])):
        r=st[q%5] if q%2 else rnd(random.randint(3,10))
        for t in range(60):
            if not r or size(r)>200: break
            for y in calls(r,(0,1,2)):
                if size(y)>300: continue
                tot+=1
                if ct(v(y),v(r))>=0: bad+=1; ex.append((r,y))
            r=random.choice(list(calls(r,(1,1,2))))
    print('runs',sys.argv[4],'calls',tot,'not falling',bad)
    for r,y in sorted(ex,key=lambda t:size(t[0]))[:6]: print('  ',show(r),'->',show(y))
