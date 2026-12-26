# walls-normal.py N [SECONDS SEED]: table P(1)={1}, P(2)={0}, part F: C = rows of points 0(Z); Z = rows of points 0(Z), 1(C), 2(C).
# No ordinals: an order on rows as written, normal rows, and a normal form nf of a row ("x at most t" means nf(x) <= t). Tests the three facts of PASSING.md:
#  fall: every call from a good row x gives a good row y with nf(y) < nf(x);  pass: from a normal t some call reaches the next smaller normal row of the list.
import sys, random, time
from functools import lru_cache, cmp_to_key
sys.setrecursionlimit(1000000)
def sg(a,b): return (a>b)-(a<b)
# --- order. A row Z is read as [E(S)] + points 0(Z'), S = its beginning of points 2 and 1. A row C is read as [P(U)] + points 0(Y), U = its beginning of points 0(Z) with Z big.
@lru_cache(None)
def big(Z): return bool(Z) and (Z[0][0]==2 or Z[0][0]==0 and big(Z[0][1]))
def cut(r,f):
    n=0
    while n<len(r) and f(r[n]): n+=1
    return r[:n],r[n:]
@lru_cache(None)
def prZ(Z):
    S,T=cut(Z,lambda p:p[0]>0)
    return ((('E',S),) if S else ())+tuple(('E',p[1]) if p[1] and all(q[0]>0 for q in p[1]) else ('0',p[1]) for p in T)     # 0(S) counts as S
@lru_cache(None)
def prC(C):
    U,T=cut(C,lambda p:big(p[1]))
    return ((('P',U),) if U else ())+tuple(('P',p[1][0][1]) if len(p[1])==1 and p[1][0][0]==1 and pureP(p[1][0][1]) else ('0',p[1]) for p in T)   # 0(1(U)) counts as U
def pureP(C): return bool(C) and all(big(p[1]) for p in C)
def lex(a,b,f):
    for x,y in zip(a,b):
        c=f(x,y)
        if c: return c
    return sg(len(a),len(b))
@lru_cache(None)
def cpt(p,q): return sg(p[0],q[0]) or cC(p[1],q[1])                       # points 1(C), 2(C): kind, then contents
@lru_cache(None)
def pZ(p,q):
    if p[0]==q[0]: return lex(p[1],q[1],cpt) if p[0]=='E' else cZ(p[1],q[1])
    return cZ(p[1],q[1])                                                   # S against 0(Z): compare S with Z
@lru_cache(None)
def cZ(a,b): return lex(prZ(a),prZ(b),pZ)
@lru_cache(None)
def pC(p,q):
    if p[0]==q[0]: return lex(p[1],q[1],lambda x,y:cZ(x[1],y[1])) if p[0]=='P' else cZ(p[1],q[1])
    return cZ(((1,p[1]),),q[1]) if p[0]=='P' else cZ(p[1],((1,q[1]),))     # U against 0(Y): compare 1(U) with Y
@lru_cache(None)
def cC(a,b): return lex(prC(a),prC(b),pC)
# --- normal form: points are added one by one, a smaller end disappears
def join(r,new,c):
    while r and c(r[-1],new)<0: r=r[:-1]
    return r+(new,)
def outZ(p): return tuple(p[1]) if p[0]=='E' else ((0,p[1]),)
def rowZ(P):                                                               # principal parts -> row; a later S is written 0(S)
    r=()
    for n,p in enumerate(P): r+=(p[1] if n==0 else ((0,p[1]),)) if p[0]=='E' else ((0,p[1]),)
    return r
def rowC(P):
    r=()
    for n,p in enumerate(P): r+=(p[1] if n==0 else ((0,((1,p[1]),)),)) if p[0]=='P' else ((0,p[1]),)
    return r
def lastS(Z):                                                              # the greatest S that is at most Z
    P=prZ(Z)
    return () if not P else P[0][1] if P[0][0]=='E' else lastS(P[0][1])
def lastU(C):                                                              # the greatest U that is at most C
    P=prC(C)
    if not P: return ()
    if P[0][0]=='P': return P[0][1]
    S=lastS(P[0][1]); return lastU(S[0][1]) if S else ()
@lru_cache(None)
def nZ(Z):
    s=()
    for k,X in Z:
        x=nZ(X) if k==0 else nC(X)
        s=rowZ(join(prZ(s),prZ(((0,x),))[0],pZ)) if k==0 else join(lastS(s),(k,x),cpt)
    return s
@lru_cache(None)
def nC(C):
    s=()
    for _,X in C:
        x=nZ(X)
        if big(x):
            s=join(lastU(s),(0,x),lambda a,b:cZ(a[1],b[1]))
        else: s=rowC(join(prC(s),prC(((0,x),))[0],pC))
    return s
def last(C):                                                              # the row without its last point (seen through points 0), and the contents if that point is 1(X), 2(X)
    S,(k,X)=C[:-1],C[-1]
    if k: return S,X
    if not X: return S,None
    Y,c=last(X); return S+((0,Y),),c
@lru_cache(None)
def mixed(Z):                                                              # something small stands in front of something big
    b=[k==2 or k==0 and big(nZ(X)) for k,X in Z]
    return any(b) and not b[0] or any(k==0 and mixed(X) for k,X in Z)
@lru_cache(None)
def good(C):                                                               # nothing small in front of something big; what is inside 1(..), 2(..) is good and stays below the row up to there
    if not C: return True
    D,X=last(C); v=nC(C)
    if any(mixed(Z) for _,Z in C) or not good(D): return False
    return X is None or good(X) and (not big(nZ(C[-1][1])) or cC(nC(X),v)<0)
def nf(C): return nC(C) if good(C) else None
# --- calls
P={1:1,2:0}
def path(r):
    c=[]
    while r[-1][1]: c.append((r[:-1],r[-1][0])); r=r[-1][1]
    return c,r[:-1],r[-1][0]
def plug(c,X):
    for S,k in reversed(c): X=S+((k,X),)
    return X
def call(r,n):
    c,S,i=path(r)
    if i==0:
        if not c: return S
        Q,j=c[-1]; return plug(c[:-1],Q+((j,S),)*(n+1))
    a=len(c)
    while a and c[a-1][1]==P[i]: a-=1
    X=S
    for _ in range(n): X=S+((i-1,plug(c[a:],X)),)
    return plug(c,X)
def show(r): return ''.join(str(k)+('('+show(X)+')' if X else '') for k,X in r)
def size(r): return sum(1+size(X) for _,X in r)
@lru_cache(None)
def rC(n): return ((),) if n==0 else tuple(p+((0,X),) for m in range(n) for p in rC(m) for X in rZ(n-1-m))
@lru_cache(None)
def rZ(n): return ((),) if n==0 else tuple(p+q for m in range(n) for p in rZ(m) for q in [((0,X),) for X in rZ(n-1-m)]+[((k,X),) for X in rC(n-1-m) for k in (1,2)])
def falls(r,ns,bad):
    v=nf(r); t=0
    for n in ns:
        y=call(r,n)
        if size(y)>400: continue
        t+=1; u=nf(y)
        if u is None: bad.append(('not good',r,y))
        elif cC(u,v)>=0: bad.append(('not falling',r,y))
    return t
if __name__=='__main__':
    N=int(sys.argv[1]); L=[]; G=[]; ngood=allr=calls=0; bad=[]
    for n in range(N+1):
        for r in rC(n):
            allr+=1; v=nf(r)
            if v is None: continue
            ngood+=1
            if v==r: L.append(r)
            G.append(r)
            if r and cC(nC(last(r)[0]),v)>=0: bad.append(('last point adds nothing',r,last(r)[0]))
            if r: calls+=falls(r,range(4),bad)
            if nf(v)!=v: bad.append(('nf not normal',r,v))
    L.sort(key=cmp_to_key(cC)); eq=sum(cC(a,b)>=0 for a,b in zip(L,L[1:])); left=[]
    before={t:s for s,t in zip(L,L[1:])}
    for t in G:                                                            # every good row, normal or not
        if not t: continue
        s=before[nf(t)] if nf(t) in before else None
        if s is None: left.append((t,())); continue
        if not any((u:=nf(call(t,n))) is not None and cC(s,u)<=0 for n in range(9)): left.append((t,s))
    print('rows of F with at most',N,'points:',allr,'good',ngood,'normal',len(L),'| equal neighbours',eq,'| calls',calls,'bad',len(bad),'| next smaller not passed',len(left),flush=True)
    for k,r,y in bad[:10]: print('  ',k,show(r),'->',show(y))
    for t,s in left[:10]: print('   not passed',show(t),'skips',show(s))
    if len(sys.argv)>2:                                                    # starts that repeat parts of themselves, and runs from them
        end=time.time()+float(sys.argv[2]); random.seed(int(sys.argv[3])); bad=[]; st=calls=0
        def rnd(d,pool,C):
            r=()
            for _ in range(random.randint(1,3)):
                k=0 if C else random.choice((0,1,2,2)); z=random.random(); cand=[x for x in pool if x[0]==(k==0)]
                X=random.choice(cand)[1] if cand and z<.45 else rnd(d-1,pool,k>0) if d and z<.9 else ()
                r+=((k,X),); pool.append((k==0,X))
                if random.random()<.15: r+=(random.choice(r),)
            return r
        while time.time()<end:
            r=rnd(3,[],True)
            for _ in range(12):
                if not r or size(r)>90 or nf(r) is None: break
                st+=1; calls+=falls(r,(0,1,2),bad); r=call(r,random.choice((0,1,1,2)))
            if st%4000<12:
                for g in list(globals().values()):
                    if hasattr(g,'cache_clear') and g.__name__ not in('rC','rZ'): g.cache_clear()
        print('random starts that repeat parts: rows',st,'calls',calls,'bad',len(bad))
        for k,r,y in sorted(bad,key=lambda t:size(t[1]))[:8]: print('  ',k,show(r),'->',show(y))
