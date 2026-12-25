"""fu-upper: each statement of PROOF.md sections 3 to 6 on its own, in the form that Lean has:
a term is c or node (j; x, y, z), j = 0 h, 1 k, 2 f, 3 g, with c in the places that the symbol does not use;
a name is a list of boxes (j; a, b, d), a place is 0 (free) or a name; only the first box that contains t is replaced.
usage: upper_f.py rounds seed steps"""
import sys, os, random
from collections import Counter
from functools import lru_cache, cmp_to_key
sys.dont_write_bytecode=True; here=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[here+'/../../paper-read/scratch']
import defs as D
from defs import S,O,cmpE,cS,cT
memo=lru_cache(maxsize=None)
srt=lambda xs: tuple(sorted(((x,O) for x in xs), key=cmp_to_key(cT), reverse=True))
G=lambda s:(0,S,S,s)
one=G(()); at=lambda s:[x[0] for x in s]
MODE=''
def inF(u): return u==S or (u[0]==0 or u[0] in(1,2) and u[1]==S or u[0]==3 and u[1]==u[2]==S) and all(map(inF,[u[1],u[2]]+at(u[3])))
bd=lambda s,u: cS(s,((u,O),))<0                    # s < [u]
# ---- terms
c=('c',); H,K,F_,G_=0,1,2,3
hh=lambda x,y:(H,x,y,c); kk=lambda x,y:(K,x,y,c); ff=lambda x,y,z:(F_,x,y,z); gg=lambda x:(G_,c,c,x)
@memo
def emb(s,t): return s==c or t!=c and (any(emb(s,x) for x in t[1:]) or s[0]==t[0] and all(emb(a,b) for a,b in zip(s[1:],t[1:])))
def rt(rng,d,P):
    if d==0 or rng.random()<.15: return c
    x=lambda: rng.choice(P) if P and rng.random()<.5 else rt(rng,d-1,P)
    y=rng.choice('gghhkkf'); return gg(x()) if y=='g' else hh(x(),x()) if y=='h' else kk(x(),x()) if y=='k' else ff(x(),x(),x())
size=lambda t: 1 if t==c else 1+sum(map(size,t[1:]))
# ---- names (interned)
TAB={}
class Nm:
    __slots__=('b','q','a','v','g')
def nm(bs):
    k=tuple((b[0],)+tuple(p if p==0 else id(p) for p in b[1:]) for b in bs)
    if k not in TAB: w=Nm(); w.b=tuple(bs); w.q={}; w.a=w.v=w.g=None; TAB[k]=w
    return TAB[k]
E=nm(())
bg,bh,bk,bf=(G_,E,E,0),(H,0,0,E),(K,0,0,E),(F_,0,0,0)
W0=nm((bg,bh,bk,bf))
pl=lambda W,p: W if p==0 else p
def hit(W,b,t): return b[0]==t[0] and all(Q(pl(W,p),x) is not None for p,x in zip(b[1:],t[1:]))
def nx(W,b,t): return [b[:i]+(Q(pl(W,b[i]),t[i]),)+b[i+1:] for i in (1,2,3) if t[i]!=c]
def Q(W,t):
    """None: t is not in S(W). Otherwise W/t (the empty name for t = c)."""
    if t==c: return E
    if t not in W.q:
        r=None
        for i,b in enumerate(W.b):
            if hit(W,b,t):
                n=nx(W,b,t); n=n[:-1] if MODE=='lose' and len(n)>1 else n
                r=nm(W.b[:i]+tuple(n)+W.b[i+1:]); break
        W.q[t]=r
    return W.q[t]
fr=lambda b: sum(p==0 for p in b[1:])
def mb(b): return G(srt([V(p) for p in b[1:] if p!=0]))
def A(W):
    if W.a is None:
        r=[[],[],[],[]]
        for b in W.b: r[fr(b)].append(mb(b))
        W.a=[srt(r[0]+([] if MODE=='noseed' else [S]))]+[srt(x) for x in r[1:]]
    return W.a
def V(W):
    if W.v is None:
        a=A(W); n=kind(W)
        if n==0: v=(0,G(a[2]),G(a[1]),a[0])
        elif n==3 and MODE!='nostage3': v=(3,S,S,a[0])
        elif n==3: v=(2,S,S,a[0])
        else: v=(n,S,S if MODE=='noq2' and n==2 else G(a[1]),a[0])
        W.v=v
    return W.v
def a0(): return G(((V(E),O),))
def kind(W):
    a=A(W)
    if not a[3]: return 0
    if not a[2]: return 1
    return 2 if cS(a[2],((a0(),O),))==0 else 3
def Iv(W):
    a=A(W); n=kind(W); e=(a0(),O)
    return n==0 or a[3]==((one,O),) and (n<3 or (MODE=='loose' or not a[1]) and cS(a[2],(e,e))==0)
def good(W):
    if W.g is None: W.g=Iv(W) and all(good(p) for b in W.b for p in b[1:] if p!=0)
    return W.g
def nboxes(w,seen):
    if id(w) in seen: return 0
    seen.add(id(w)); return len(w.b)+sum(nboxes(p,seen) for b in w.b for p in b[1:] if p!=0)
# ---- the statements
SY='hkfg'
def step(W,t,n,bad,cov):
    """W good, t in S(W), t != c: Lemma 5 with its parts."""
    X=Q(W,t); a,x=A(W),A(X); v,w=V(W),V(X); k=kind(W)
    i=next(i for i,b in enumerate(W.b) if hit(W,b,t)); B=W.b[i]; l=fr(B)
    cov['kind %d  %s  %d free'%(k,SY[t[0]],l)]+=1
    if k: cov['kind %d -> %d by %s'%(k,kind(X),SY[t[0]])]+=1
    n['5']+=1
    bad['4a sums above l stay']+=any(cS(x[j],a[j]) for j in range(l+1,4))
    bad['4b sum l falls']+=cS(x[l],a[l])>=0
    bad['4c atoms below l are < V(W)']+=any(not bd(x[j],v) for j in range(l))
    new=nx(W,B,t)
    bad['3a new box: l free and m < m(B), or fewer free']+=any(not(fr(b)<l or fr(b)==l and cmpE(mb(b),mb(B))<0) for b in new)
    bad['3b values in a new box < V(W)']+=any(cmpE(V(p),v)>=0 for b in new for p in b[1:] if p!=0)
    bad['5a W/t good']+=not good(X)
    bad['5b V(W/t) < V(W)']+=cmpE(w,v)>=0
    bad['value not in F']+=not inF(w)
    return X
def static(W,n,bad,gd=True):
    """for every name: V(E) least, A2 and A3; for good ones: atoms below V(W)"""
    a=A(W); v=V(W); n['names']+=1; e=(a0(),O)
    bad['2a V(empty) <= V(W)']+=cmpE(V(E),v)>0
    bad['2b A3 empty or >= [G[]]']+=bool(a[3]) and cS(((one,O),),a[3])>0
    bad['2c A2 empty, = [a0], or >= [a0,a0]']+=bool(a[2]) and cS(a[2],(e,))!=0 and cS((e,e),a[2])>0
    if gd: bad['2d atoms of A0,A1,A2 < V(W)']+=any(not bd(a[j],v) for j in range(3))
def rname(rng,P,T):
    """a random good name with places from P"""
    k=rng.randrange(4); p=lambda: rng.choice(P); bs=[]
    if k: bs.append(bf)
    if k==3: bs+=[bh,bk]
    if k==2: bs.append(rng.choice([bh,bk]))
    for _ in range(rng.randrange(1,4)):
        y=rng.choice('ghkf'); f=rng.choice([0]*1+[1]*2+([2]*2 if k==0 else [])) if k<3 else rng.choice([0,1]) if MODE=='loose' else 0
        if y=='g': b=(G_,E,E,0 if f else p())
        elif y in'hk':
            q=[p(),p()]
            for i in rng.sample(range(2),min(f,2)): q[i]=0
            b=(H if y=='h' else K,q[0],q[1],E)
        else:
            q=[p(),p(),p()]
            for i in rng.sample(range(3),f): q[i]=0
            b=(F_,)+tuple(q)
        bs.append(b)
    rng.shuffle(bs); return nm(bs)
def run(rounds,seed,steps):
    n,bad,cov=Counter(),Counter(),Counter()
    for r in range(rounds):
        TAB.clear(); TAB[()]=E; E.q,E.a,E.v,E.g={},None,None,None; W0.q,W0.a,W0.v,W0.g={},None,None,None
        for w in(W0,): TAB[tuple((b[0],)+tuple(p if p==0 else id(p) for p in b[1:]) for b in w.b)]=w
        rng=random.Random(seed+r); P=[]
        for d in(1,2,3): P=list(dict.fromkeys(P+[t for t in (rt(rng,d,P) for _ in range(70)) if size(t)<18]))
        bad['1 term not in S(W0)']+=sum(Q(W0,t) is None for t in P); T=[t for t in P if t!=c]; pool=[E]
        def lemA(W,t,X,ss):
            for s in ss:
                if Q(W,s) is not None and not emb(t,s): n['allowed']+=1; bad['A allowed term lost']+=Q(X,s) is None
        for q in range(3):                              # sequences from W0
            t=rng.choice(T); X=Q(W0,t); cur=T; w={3:3,0:2,1:2,2:0}[t[0]]
            n['6']+=1; cov['W0/%s kind %d'%(SY[t[0]],kind(X))]+=1; bad['6 W0/t good, of its kind']+=not good(X) or kind(X)!=w; bad['value not in F']+=not inF(V(X)); lemA(W0,t,X,T)
            for k in range(steps):
                static(X,n,bad); pool.append(X)
                cur=[s for s in cur if not emb(t,s)]; bad['A allowed term lost']+=sum(Q(X,s) is None for s in cur)
                if not cur or nboxes(X,set())>1500: break
                t=rng.choice(cur)
                if Q(X,t) is None: break
                W=X; X=step(W,t,n,bad,cov); lemA(W,t,X,cur)
        for q in range(12):                             # good names that need not come from W0
            W=rname(rng,pool[:12],T); n['random names']+=1; bad['rname not good']+=not good(W); static(W,n,bad)
            ts=[t for t in rng.sample(T,min(40,len(T))) if Q(W,t) is not None][:6]
            for t in ts: lemA(W,t,step(W,t,n,bad,cov),T[:60])
            if len(pool)<40 and nboxes(W,set())<60: pool.append(W)
        for q in range(8):                              # any names, for 2a to 2c
            W=nm([(y:=rng.randrange(4),)+tuple(rng.choice([0]+pool[:12]) for _ in range(3)) for _ in range(rng.randrange(4))]); static(W,n,bad,False)
    return n,bad,cov
# ---- the facts on the comparator, on random expressions
def rx(rng,d,P):
    if d==0 or rng.random()<.15: return S
    x=lambda: rng.choice(P) if P and rng.random()<.6 else rx(rng,d-1,P)
    m=rng.choice([0,0,1,2,3]); s=srt([x() for _ in range(rng.choice([0,1,1,2]))])
    return (0,x(),x(),s) if m==0 else (m,S,x() if m<3 else S,s)
def facts(rounds,seed,wrong=False):
    n,bad=Counter(),Counter()
    for r in range(rounds):
        rng=random.Random(seed+r); P=[]
        for d in(1,2,3): P=list(dict.fromkeys(P+[u for u in (rx(rng,d,P) for _ in range(60)) if len(str(u))<500]))
        for _ in range(1500):
            u,v=rng.choice(P),rng.choice(P); s=srt(rng.choice(P) for _ in range(rng.randrange(4))); xs=[rng.choice(P) for _ in range(3)]
            # (a) one atom u replaced by smaller ones
            L=[x for x in xs if cmpE(x,u)<0]; n['a']+=1; bad['a']+=cS(srt(at(s)+L),srt(at(s)+[u]))>=0
            # (b) G(s) < v iff s < [v], for v of a stage above 0 or with p above the seed
            if v!=S and (wrong or v[0]>0 or v[1]!=S): n['b']+=1; bad['b']+=(cmpE(G(s),v)<0)!=bd(s,v)
            # (c) parts
            if v!=S: n['c']+=1; bad['c']+=not(cmpE(v[1],v)<0 and cmpE(v[2],v)<=0 and (cmpE(v[2],v)<0 or not v[3]) and cS(v[3],((v,O),))<=0)
            # (d) the rule
            if u!=S and v!=S:
                k=3 if u[0]!=v[0] else next((i for i in(1,2) if cmpE(u[i],v[i])),0)
                lo=u[0]<v[0] if k==3 else cmpE(u[k],v[k])<0 if k else cS(u[3],v[3])<0
                hyp=lo and (k==0 or bd(u[3],v) and (k==2 or cmpE(u[2],v)<0) and (k<3 or cmpE(u[1],v)<0))
                if wrong and lo and k==3: hyp=True
                if hyp: n['d']+=1; n['d, first difference '+['s','p','q','stage'][k]]+=1; bad['d']+=cmpE(u,v)>=0
    return n,bad
sh=lambda x: ', '.join('%s: %d'%i for i in sorted(x.items()) if i[1]) or 'none'
if __name__=='__main__':
    a,sd,st=map(int,sys.argv[1:4])
    for w in(False,True):
        n,b=facts(a//4+1,sd,w); print('FACTS',"without the conditions in (b), (d)" if w else '','\n  cases ',sh(n),'\n  FAILED',sh(b),flush=True)
    for MODE in('','nostage3','noq2','noseed','loose','lose'):
        n,b,cv=run(a if not MODE else max(a//4,3),sd,st); print('STEP',MODE or '(as in the proof)','\n  cases ',sh(n),'\n  FAILED',sh(b),flush=True)
        if not MODE: print('\n'.join('    %-28s %d'%i for i in sorted(cv.items())),flush=True)
