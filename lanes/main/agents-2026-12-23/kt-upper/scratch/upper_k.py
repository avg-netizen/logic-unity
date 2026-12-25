"""kt-upper: each statement of PROOF.md on its own, in the form that Lean has.
A tree is ('a', i) or (j; x, y, z), i, j < 4. A name is a list of boxes ('a', i) or (j; a, b, d), a place is 0 (free) or a name; the first box that contains t is replaced.
K+ : seed, <n;p,q;s> with n < 4, and w_i = <4;seed,seed;[seed]*i>, i = 0, 1, 2.
usage: upper_k.py rounds seed steps"""
import sys, os, random
from collections import Counter
from functools import lru_cache, cmp_to_key
sys.dont_write_bytecode=True; here=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[here+'/../../paper-read/scratch']
import defs as D
from defs import S,O,cmpE,cS,cT
memo=lru_cache(maxsize=None); MODE=''
srt=lambda xs: tuple(sorted(((x,O) for x in xs), key=cmp_to_key(cT), reverse=True))
G=lambda s:(0,S,S,s)
at=lambda s:[x[0] for x in s]
WI=[(4,S,S,srt([S]*i)) for i in range(3)]
@memo
def inK(u): return u==S or u in WI or u[0]<4 and all(map(inK,[u[1],u[2]]+at(u[3])))
bd=lambda s,u: cS(s,((u,O),))<0
# ---- trees
At=[('a',i) for i in range(4)]
@memo
def emb(s,t):
    if t[0]=='a': return s==t
    return any(emb(s,x) for x in t[1:]) or s[0]==t[0] and all(emb(a,b) for a,b in zip(s[1:],t[1:]))
def rt(rng,d,P):
    if d==0 or rng.random()<.15: return rng.choice(At)
    x=lambda: rng.choice(P) if P and rng.random()<.6 else rt(rng,d-1,P)
    return (rng.randrange(4),x(),x(),x())
size=lambda t: 1 if t[0]=='a' else 1+sum(map(size,t[1:]))
# ---- lower side
@memo
def I(m,u):
    if u==S: return At[1] if m=='seed is a1' else (1,At[0],At[0],At[0])
    if u in WI: return At[1+WI.index(u)]
    return (u[0],I(m,u[1]),I(m,u[2]),L(m,u[3]))
@memo
def L(m,s): return At[0] if not s else (0,I(m,s[0][0]),At[0],L(m,s[1:]))
def rx(rng,d,P):
    if d==0 or rng.random()<.2: return rng.choice([S,S]+WI)
    x=lambda: rng.choice(P) if P and rng.random()<.6 else rx(rng,d-1,P)
    return (rng.randrange(4),x(),x(),srt([x() for _ in range(rng.choice([0,0,1,1,2]))]))
def lower(m,rounds,seed):
    n,b=Counter(),Counter()
    for r in range(rounds):
        rng=random.Random(seed+r); P=[S]+WI
        for d in(1,2,3): P=list(dict.fromkeys(P+[u for u in (rx(rng,d,P) for _ in range(45)) if len(str(u))<500]))
        P=P[:4]+rng.sample(P[4:],min(80,len(P)-4)); Z=[()]+[srt(rng.choice(P) for _ in range(rng.randrange(1,4))) for _ in range(40)]
        b['not in K+']+=sum(not inK(u) for u in P)
        for X,kx in((P,'u'),(Z,'s')):
            for Y,ky in((P,'v'),(Z,'t')):
                for x in X:
                    for y in Y:
                        if emb((I if kx=='u' else L)(m,x),(I if ky=='v' else L)(m,y)):
                            c=kx+ky; n[c]+=1
                            b[c]+=cmpE(x,y)>0 if c=='uv' else not y or cmpE(x,y[0][0])>0 if c=='ut' else cS(x,((y,O),))>0 if c=='sv' else cS(x,y)>0
    return n,b
# ---- names (interned)
TAB={}
class Nm:
    __slots__=('b','q','a','v','g')
def nm(bs):
    k=tuple(b if b[0]=='a' else (b[0],)+tuple(p if p==0 else id(p) for p in b[1:]) for b in bs)
    if k not in TAB: w=Nm(); w.b=tuple(bs); w.q={}; w.a=w.v=w.g=None; TAB[k]=w
    return TAB[k]
FR=[(j,0,0,0) for j in range(4)]
pl=lambda W,p: W if p==0 else p
def hit(W,b,t): return b==t if t[0]=='a' else b[0]==t[0] and all(Q(pl(W,p),x) is not None for p,x in zip(b[1:],t[1:]))
def nx(W,b,t): return [] if t[0]=='a' else [b[:i]+(Q(pl(W,b[i]),t[i]),)+b[i+1:] for i in (1,2,3)]
def Q(W,t):
    if t not in W.q:
        r=None
        for i,b in enumerate(W.b):
            if hit(W,b,t):
                n=nx(W,b,t); n=n[:-1] if MODE=='lose' else n; r=nm(W.b[:i]+tuple(n)+W.b[i+1:]); break
        W.q[t]=r
    return W.q[t]
fr=lambda b: 0 if b[0]=='a' else sum(p==0 for p in b[1:])
mb=lambda b: G(srt([V(p) for p in b[1:] if p!=0])) if b[0]!='a' else G(())
nF=lambda W: sum(fr(b)==3 for b in W.b)
nC=lambda W: sum(b[0]=='a' for b in W.b)
def A(W):
    if W.a is None:
        r=[[],[],[]]
        for b in W.b:
            if fr(b)<3: r[fr(b)].append(mb(b))
        W.a=[srt(r[0]+[S]),srt(r[1]),srt(r[2])]
    return W.a
def V(W):
    if W.v is None:
        a=A(W); n=nF(W); j=nC(W)
        W.v=(n,G(a[2]),G(a[1]),a[0]) if n<4 else S if j==0 or MODE=='short' and j==1 else WI[min(j,3)-1] if MODE not in('short','oneconst') else (3,S,S,srt([S]*j)) if MODE=='short' else WI[0]
    return W.v
four=lambda W: all(b[0]=='a' or fr(b)==3 for b in W.b)
def good(W):
    if W.g is None: W.g=nF(W)<=4 and (nF(W)<4 or four(W) and nC(W)<=3) and all(good(p) for b in W.b if b[0]!='a' for p in b[1:] if p!=0)
    return W.g
def nboxes(w,seen):
    if id(w) in seen: return 0
    seen.add(id(w)); return len(w.b)+sum(nboxes(p,seen) for b in w.b if b[0]!='a' for p in b[1:] if p!=0)
# ---- the statements
def step(W,t,n,bad,cov):
    X=Q(W,t); a,x=A(W),A(X); v,w=V(W),V(X); k=nF(W)
    i=next(i for i,b in enumerate(W.b) if hit(W,b,t)); B=W.b[i]; l=fr(B)
    cov['kind %d  %s  %s'%(k,'constant' if t[0]=='a' else 'node    ','' if t[0]=='a' else '%d free'%l)]+=1; n['5']+=1
    if k==4: bad['2 a name of kind 4 with S(W) not empty has a constant']+=nC(W)==0
    bad['4 number of free boxes']+=nF(X)!=k-(l==3)
    if k==4 and t[0]=='a': bad['4 kind 4, constant']+=nC(X)+1!=nC(W) or not four(X)
    bad['4a sums above l stay']+=any(cS(x[j],a[j]) for j in range(l+1,3))
    if l<3: bad['4b sum l falls']+=cS(x[l],a[l])>=0
    bad['4c atoms below l are < V(W)']+=any(not bd(x[j],v) for j in range(l))
    new=nx(W,B,t)
    bad['3a']+=any(not(fr(b)<l or fr(b)==l and cmpE(mb(b),mb(B))<0) for b in new)
    bad['3b']+=any(cmpE(V(p),v)>=0 for b in new for p in b[1:] if p!=0)
    bad['5a W/t good']+=not good(X); bad['5b V(W/t) < V(W)']+=cmpE(w,v)>=0; bad['value not in K+']+=not inK(w)
    return X
def static(W,n,bad):
    n['names']+=1
    if nF(W)<4 or nC(W): bad['2 atoms of A0,A1,A2 < V(W)']+=any(not bd(A(W)[j],V(W)) for j in range(3))
def rname(rng,P):
    k=rng.randrange(5); bs=rng.sample(FR,k)
    if k==4: bs+=rng.sample(At,rng.randrange(4))
    else:
        bs+=[rng.choice(At) for _ in range(rng.randrange(5))]
        for _ in range(rng.randrange(1,5)):
            q=[rng.choice(P) for _ in range(3)]
            for i in rng.sample(range(3),rng.randrange(3)): q[i]=0
            bs.append((rng.randrange(4),)+tuple(q))
    rng.shuffle(bs); return nm(bs)
def run(rounds,seed,steps):
    n,bad,cov=Counter(),Counter(),Counter()
    for r in range(rounds):
        TAB.clear(); W0=nm(At+FR); rng=random.Random(seed+r); P=list(At)
        for d in(1,2,3): P=list(dict.fromkeys(P+[t for t in (rt(rng,d,P) for _ in range(60)) if size(t)<18]))
        bad['1 tree not in S(W0)']+=sum(Q(W0,t) is None for t in P); pool=[]
        def lemA(W,t,X,ss):
            for s in ss:
                if Q(W,s) is not None and not emb(t,s): n['allowed']+=1; bad['A allowed tree lost']+=Q(X,s) is None
        for q in range(4):
            t=rng.choice(At) if q%2 else rng.choice(P); X=Q(W0,t); cur=P
            n['6']+=1; cov['W0/%s kind %d'%('constant' if t[0]=='a' else 'node',nF(X))]+=1; bad['6 W0/t good, of its kind']+=not good(X) or nF(X)!=(4 if t[0]=='a' else 3); bad['value not in K+']+=not inK(V(X)); lemA(W0,t,X,P)
            for k in range(steps):
                static(X,n,bad); pool.append(X); cur=[s for s in cur if not emb(t,s)]; bad['A allowed tree lost']+=sum(Q(X,s) is None for s in cur)
                if not cur or nboxes(X,set())>1200: break
                cs=[s for s in cur if s[0]=='a']; t=rng.choice(cs) if cs and rng.random()<.35 else rng.choice(cur)
                if Q(X,t) is None: break
                W=X; X=step(W,t,n,bad,cov); lemA(W,t,X,cur)
        pool.append(nm(FR)); pool=[p for p in pool if nboxes(p,set())<80] or [nm(FR)]
        for q in range(14):
            W=rname(rng,pool[-12:]); n['random names']+=1; bad['rname not good']+=not good(W); static(W,n,bad)
            for t in [t for t in rng.sample(P,min(40,len(P)))+At if Q(W,t) is not None][-7:]: lemA(W,t,step(W,t,n,bad,cov),P[:60])
            if nF(W)==4 and nC(W)==0: bad['2 S(W) empty']+=any(Q(W,t) is not None for t in P)
            if len(pool)<60 and nboxes(W,set())<60: pool.append(W)
    return n,bad,cov
def below(rounds,seed):
    n=b=0
    for r in range(rounds):
        rng=random.Random(seed+r); P=[S]
        for d in(1,2,3): P=list(dict.fromkeys(P+[u for u in (rx(rng,d,P) for _ in range(60)) if len(str(u))<500 and '(4' not in str(u)]))
        n+=len(P); b+=sum(cmpE(u,WI[0])>=0 for u in P)
    return dict(short_K=n,not_below_w0=b)
sh=lambda x: ', '.join('%s: %d'%i for i in sorted(x.items()) if i[1]) or 'none'
if __name__=='__main__':
    a,sd,st=map(int,sys.argv[1:4])
    for m in('','seed is a1'):
        n,b=lower(m,a//4+1,sd); print('LOWER',m or '(as in the proof)','\n  embedded',sh(n),'\n  FAILED',sh(b),flush=True)
    print('BELOW',below(a//4+1,sd))
    for MODE in('','short','oneconst','lose'):
        n,b,cv=run(a if not MODE else max(a//4,3),sd,st); print('STEP',MODE or '(as in the proof)','\n  cases ',sh(n),'\n  FAILED',sh(b),flush=True)
        if not MODE: print('\n'.join('    %-28s %d'%i for i in sorted(cv.items())),flush=True)
