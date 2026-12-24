"""Small tests for the two maps of NOTE.md. Trees: int = constant a_i, tuple (j,x,y,z) = b_j(x,y,z)."""
import itertools, random, sys
from functools import lru_cache
sys.setrecursionlimit(10000)
@lru_cache(None)
def emb(s,t):
    if isinstance(t,int): return s==t
    if any(emb(s,t[i]) for i in (1,2,3)): return True
    return (not isinstance(s,int)) and s[0]==t[0] and all(emb(s[i],t[i]) for i in (1,2,3))
# scripts: None | ('s',p) | (';',s,t) | ('^',s,a)
def live(s): return s is not None and (s[0]=='s' or live(s[1]) or (s[0]==';' and live(s[2])))
def sel(f,s):
    if s is None: return None
    if s[0]=='s': return s if f(s[1]) else None
    if s[0]==';': return (';',sel(f,s[1]),sel(f,s[2]))
    return ('^',sel(f,s[1]),s[2])
def proc(i,x,t):
    if t is None: return x
    if t[0]=='s': return ('^',x,('s',0)) if t[1]==i else (';',x,t)
    if t[0]==';': return proc(i,proc(i,x,t[1]),t[2])
    s,a=t[1],t[2]
    if not live(a): return proc(i,x,s)
    b,c=sel(lambda p:p==i,s),sel(lambda p:p!=i,s)
    return ('^',(';',x,c),('^',b,a)) if live(b) else (';',x,('^',c,a))
def read(d,w): return None if not w else proc(d,('s',w[0]),read(d+1,w[1:]))
def A(X,s):
    if s is None: return 0
    if s[0]=='s': return X[s[1]] if s[1]<len(X) else 1
    if s[0]==';': return (0,A(X,s[1]),A(X,s[2]),0)
    return (1,A(X,s[1]),A((),s[2]),0) if live(s[1]) else 0
# sources: 0 | ('r',t) | ('m',p,q,K,w)
def ts(p):
    if p==0: return 2
    if p[0]=='r':
        t=ts(p[1]); return 2 if t==2 else (3,0,0,t)
    return (2,ts(p[1]),ts(p[2]),A(tuple(map(ts,p[3])),read(len(p[3]),p[4])))
# clean terms, as trees over c=2: g=(3,2,2,x) h=(0,x,y,2) k=(1,x,e,2) f=(2,x,y,z)
c=2
def Bl(e,l,i):
    if e==c: return (l,i)
    if e[0]==0:
        X=Bl(e[1],l,i); return X+Bl(e[2],l,i+len(X))+(i,)
    X=Bl(e[1],l,i); return X+Bl(e[2],i,i+len(X))
@lru_cache(None)
def gam(t):
    if t==c: return ('m',0,0,(0,),(0,))
    j,x,y,z=t
    if j==2: return ('m',gam(x),gam(y),(gam(z),),(0,))
    if j==3: return ('r',gam(z))
    if j==0: return ('m',0,0,(gam(x),gam(y)),(0,1))
    return ('m',0,0,(gam(x),),(0,)+Bl(y,1,2))
def scoped(p):
    if p==0: return True
    if p[0]=='r': return scoped(p[1])
    d=len(p[3]); return all(map(scoped,(p[1],p[2])+p[3])) and all(a<d+k for k,a in enumerate(p[4]))
G=lru_cache(None)(lambda t: ts(gam(t)))
def lab(n):   # labels with n symbols
    if n==1: return [c]
    return [(j,x,y,c) for a in range(1,n-1) for x in lab(a) for y in lab(n-1-a) for j in (0,1)]
@lru_cache(None)
def terms(n):
    if n==1: return [c]
    r=[(3,c,c,x) for x in terms(n-1)]
    for a in range(1,n-1):
        for x in terms(a):
            r+=[(0,x,y,c) for y in terms(n-1-a)]+[(1,x,y,c) for y in lab(n-1-a)]
            for b in range(1,n-1-a): r+=[(2,x,y,z) for y in terms(b) for z in terms(n-1-a-b)]
    return r
def rnd(n,full=False,labonly=False):
    if n<=1: return c
    k=random.random()
    if n==2 or (k<.2 and not labonly): return (3,c,c,rnd(n-1)) if not labonly else c
    a=random.randint(1,n-2)
    if labonly: return (random.randint(0,1),rnd(a,labonly=True),rnd(n-1-a,labonly=True),c)
    if k<.45: return (0,rnd(a),rnd(n-1-a),c)
    if k<.75: return (1,rnd(a),rnd(n-1-a,labonly=True),c)
    if n<4: return (0,rnd(a),rnd(n-1-a),c)
    a=random.randint(1,n-3); b=random.randint(1,n-2-a); return (2,rnd(a),rnd(b),rnd(n-1-a-b))
# upper map on trees of sources
def kap(e):
    if e==1: return (1,c,c,c)
    if e==0: return (0,c,c,c)
    return (e[0],kap(e[1]),kap(e[2]),c)
def dlt(t):
    if t==2: return (2,c,c,c)
    if t==0: return (3,c,c,c)
    if t==1: return 'one'
    j,x,y,z=t
    if j==0: return (0,dlt(x),dlt(y),c)
    if j==1: return (1,dlt(x),kap(y),c)
    if j==2: return (2,dlt(x),dlt(y),dlt(z))
    return (3,c,c,dlt(z))
def rsrc(n):
    if n<=1: return 0
    if random.random()<.25: return ('r',rsrc(n-1))
    d=random.randint(0,min(3,n-1)); m=max(1,(n-1)//(d+2))
    K=tuple(rsrc(random.randint(1,m)) for _ in range(d)); L=random.randint(0,6) if d else 0
    return ('m',rsrc(random.randint(1,m)),rsrc(random.randint(1,m)),K,tuple(random.randint(0,d+k-1) for k in range(L)))
def main():
    random.seed(1)
    T=[t for n in range(1,7) for t in terms(n)]; bad=tot=0
    print('terms',len(T),'all legal',all(scoped(gam(t)) for t in T))
    for u in T:
        for v in T:
            tot+=1; bad+= emb(G(u),G(v)) and not emb(u,v)
    print('gamma, all pairs',tot,'false',bad)
    lb=[e for n in range(1,10) for e in lab(n)]; bad=tot=0
    LT=[(1,c,e,c) for e in lb]
    for u in LT[:400]:
        for v in LT[:400]:
            tot+=1; bad+= emb(G(u),G(v)) and not emb(u,v)
    print('gamma, labels',tot,'false',bad)
    bad=pos=0
    for _ in range(40000):
        u,v=rnd(random.randint(1,9)),rnd(random.randint(5,22)); e=emb(G(u),G(v)); pos+=e; bad+= e and not emb(u,v)
    print('gamma, random: embedded',pos,'false',bad)
    S=list({ts(rsrc(random.randint(1,14))) for _ in range(6000)}); bad=pos=0
    D={t:dlt(t) for t in S}
    print('source trees',len(S))
    for _ in range(300000):
        u,v=random.choice(S),random.choice(S); e=emb(D[u],D[v]); pos+=e; bad+= e and not emb(u,v)
    print('delta, random: embedded',pos,'false',bad)
main()
