"""Own test of kruskal-case/CANONICAL.md. Values, comparator, tidy, words, real from PROOF.md sections 2 to 4 (= clauses of RoadWeakBaseFinCanon);
scripts and trees from maps.py. Does not use paper-read/scratch/defs.py or canonical.py."""
import random,sys,io,contextlib
from functools import lru_cache
src=open('maps.py').read().split('random.seed(20261224)')[0]; exec(src)
sys.setrecursionlimit(100000)
# notations: () = 0, (e,n,r) = w^e*n + r
def nc(x,y):
    if x==() or y==(): return (x!=())-(y!=())
    return nc(x[0],y[0]) or (x[1]>y[1])-(x[1]<y[1]) or nc(x[2],y[2])
def add(x,y):
    if x==(): return y
    s=add(x[2],y)
    if s==(): return (x[0],x[1],())
    c=nc(x[0],s[0])
    return s if c<0 else (x[0],x[1]+s[1],s[2]) if c==0 else (x[0],x[1],s)
def om(e): return (e,1,())
def ntimes(x,f): return () if x==() else x if f==() else om(add(x[0],f))
ONE=om(())
# expressions: 0 = seed, (n,p,q,c); sums: tuples of (atom or None, notation)
@lru_cache(None)
def cE(u,v):
    if u==0 or v==0: return (u!=0)-(v!=0)
    n,p,q,c=u; m,a,b_,d=v
    if n<m: return s1(u,v)
    if n>m: return -s1(v,u)
    k=cE(p,a)
    if k<0: return s2(u,v)
    if k>0: return -s2(v,u)
    k=cE(q,b_)
    if k<0: return s3(u,v)
    if k>0: return -s3(v,u)
    return cS(c,d)
def cT(s,t):
    if s[0] is None or t[0] is None:
        return nc(s[1],t[1]) if s[0] is t[0] else -1 if s[0] is None else 1
    return cE(s[0],t[0]) or nc(s[1],t[1])
def cS(c,d):
    if not c or not d: return bool(c)-bool(d)
    return cT(c[0],d[0]) or cS(c[1:],d[1:])
def s3(u,x):
    c=u[3]
    if not c or c[0][0] is None: return -1
    k=cE(c[0][0],x)
    return k or (0 if len(c)==1 and c[0][1]==() else 1)
def s2(u,x):
    k=cE(u[2],x)
    return 1 if k>0 else s3(u,x) if k<0 else (0 if not u[3] else 1)
def s1(u,x): return s2(u,x) if cE(u[1],x)<0 else 1
def cnf(s):
    if s[0]=='nil': return ()
    if s[0]=='say': return ONE
    if s[0]=='seq': return add(cnf(s[1]),cnf(s[2]))
    return ntimes(cnf(s[1]),cnf(s[2]))
def plus(x,y):
    if not y: return x
    if not x: return y
    return y if cT(x[0],y[0])<0 else (x[0],)+plus(x[1:],y)
def sE(E,s):
    if s[0]=='nil': return ()
    if s[0]=='say': return ((E[s[1]],()),) if s[1]<len(E) else ((None,()),)
    if s[0]=='seq': return plus(sE(E,s[1]),sE(E,s[2]))
    x,f=sE(E,s[1]),cnf(s[2])
    return x if f==() or not x else ((x[0][0],add(x[0][1],f)),)
def val(p,n):
    if p[0]=='seed': return 0
    if p[0]=='rai': return val(p[1],n+1)
    _,a,q,K,w=p
    return (n,val(a,n),val(q,n),sE([val(x,n) for x in K],read(len(K),list(w))))
@lru_cache(None)
def tidy(u):
    if u==0: return 0
    n,p,q,c=u; p,q=tidy(p),tidy(q); c=tuple((None if a is None else tidy(a),e) for a,e in c); w=(n,p,q,c)
    h=0 if not c or c[0][0] is None else c[0][0]
    return q if cE(w,q)==0 else h if cE(w,h)==0 else w
def sh_(a,n,w): return [p+n if p>=a else p for p in w]
def join(d,w,z): return w+sh_(d,len(w),z)
def tg(d,w): return [d if p<3 else d+1+p-3 for p in w]
def pw(x):
    if x==(): return []
    v=[0]+tg(3,pw(x[0])); r=[]
    for _ in range(x[1]): r=join(3,r,v)
    return join(3,r,pw(x[2]))
def digits(d,i,s): return [] if not s else join(d,[i]+tg(d,pw(s[0][1])),digits(d,i+1,s[1:]))
def real(i,u):
    if u==0: return SEED
    j,a,q,s=u
    r=mv(real(j,a),real(j,q),[SEED if x is None else real(j,x) for x,_ in s],digits(len(s),0,s))
    for _ in range(j-i): r=('rai',r)
    return r
def canon(p): return real(0,tidy(val(p,0)))
W=om(ONE); EX=[W,om(om(ONE)),om(add(ONE,ONE)),om(W),om(add(W,ONE)),om(om(W))]
@lru_cache(None)
def g1(t):   # the map of the page; ('k',x,i): exponent EX[i]
    if t=='c': return mv(SEED,SEED,[],[])
    if t[0]=='g': return ('rai',g1(t[1]))
    if t[0]=='f': return mv(g1(t[1]),g1(t[2]),[g1(t[3])],[0,1])
    e=EX[t[2]]; return mv(SEED,SEED,[g1(t[1])],[0]+tg(1,pw(e)))
G1=lru_cache(None)(lambda t: ts(g1(t)))
def TE(i): return sA([],read(1,[0]+tg(1,pw(EX[i]))))[3]
TEX=[TE(i) for i in range(len(EX))]
ch=lambda t: () if t=='c' else t[1:2] if t[0]=='k' else t[1:]
@lru_cache(None)
def le(s,t):
    if any(le(s,x) for x in ch(t)): return True
    if s=='c' or t=='c': return s==t
    return s[0]==t[0] and (s[0]!='k' or emb(TEX[s[2]],TEX[t[2]])) and all(map(le,ch(s),ch(t)))
def good(t): 
    p=g1(t); return canon(p)==p and tidy(val(p,0))==val(p,0)
# 1. all terms over c, g, f up to size N, all pairs
N=9; A={1:['c']}
for n in range(2,N+1):
    A[n]=[('g',x) for x in A[n-1]]+[('f',x,y,z) for i in range(1,n-2) for j in range(1,n-1-i) for x in A[i] for y in A[j] for z in A[n-1-i-j]]
L=[t for n in A for t in A[n]]
print('all terms of size <=',N,len(L),'not canonical',sum(not good(t) for t in L))
def allpairs(L):
    pos=bad=mis=0
    for s in L:
        for t in L:
            a,b_=emb(G1(s),G1(t)),le(s,t); pos+=a; bad+=a and not b_; mis+=b_ and not a
    return len(L)**2,pos,bad,mis
print('all pairs, embedded, false, missed',allpairs(L))
# 2. larger random terms with k_e
random.seed(1224)
def rn(n,sy):
    if n<=1: return 'c'
    o=random.choice(sy)
    if o=='g': return ('g',rn(n-1,sy))
    if o=='k': return ('k',rn(n-1,sy),random.randrange(len(EX)))
    a,b_=random.randint(1,max(1,n//2)),random.randint(1,max(1,n//2)); return ('f',rn(a,sy),rn(b_,sy),rn(max(1,n-1-a-b_),sy))
R=list({rn(random.randint(8,40),'ggfff') for _ in range(4000)}); print('random terms',len(R),'not canonical',sum(not good(t) for t in R))
K=list({rn(random.randint(1,9),'gfkk') for _ in range(6000)}); print('with k_e',len(K),'not canonical',sum(not good(t) for t in K))
K.sort(key=lambda t:len(repr(t))); print('  pairs of the first 1500, embedded, false, missed (T_e embeds, J_e does not)',allpairs(K[:1500]))
# 3. tree formulas
z=at(0)
def tf(t):
    if t=='c': return G1(t)==b(2,at(2),at(2),z)
    if t[0]=='g': return G1(t)==b(3,z,z,G1(t[1]))
    if t[0]=='f': return G1(t)==b(2,G1(t[1]),G1(t[2]),b(1,G1(t[3]),at(1),z))
    T=G1(t); return T[:4]==('b',2,at(2),at(2)) and T[4]==b(1,T[4][2],TEX[t[2]],z) and is0(T[4][2],lambda u:u==G1(t[1]))   # first place b0(X,J,a0), J only of a0's
print('tree formulas fail',sum(not tf(t) for t in L+R+K))
# 4. controls: the program must reject the old sources and find their false pairs
def old(t): return mv(SEED,SEED,[SEED],[0]) if t=='c' else ('rai',old(t[1])) if t[0]=='g' else mv(old(t[1]),old(t[2]),[old(t[3])],[0])
print('control, old f with word [0]: not canonical',sum(canon(old(t))!=old(t) for t in L),'of',len(L))
def h2(x,y): return mv(SEED,SEED,[x,y],[0,1])
v=[g1(t) for t in L[:60]]
r=[(cE(val(x,0),val(y,0))>=0,canon(h2(x,y))==h2(x,y)) for x in v for y in v]
print('control, h(x,y): canonical',sum(b_ for _,b_ in r),'of',len(r),'; canonical iff x>=y:',all(a==b_ for a,b_ in r))
print('exponent trees: distinct',len(set(TEX)),'embedded pairs',[(i,j) for i in range(len(EX)) for j in range(len(EX)) if i!=j and emb(TEX[i],TEX[j])])
# negative examples of the page: a label on f, and the three tries for h
def mvs(p,q,c): return mv(p,q,[a for a,_ in c],digits(len(c),0,c))
WW=om(om(ONE)); Q=[ONE]+EX
fe=lambda i,x,y,z: mvs(x,y,[(z,Q[i])])
c0=g1('c'); gc=g1(('g','c'))
s1_=ts(fe(1,c0,gc,c0)); t1_=ts(fe(0,c0,gc,fe(1,c0,c0,c0)))
print('f with a label inside z: embedded',emb(s1_,t1_),'(terms: not embedded, since the outer label is smaller and the inner f has c in place of g c)')
H1=lambda x,y: mvs(SEED,SEED,[(x,om(ONE)),(y,((),2,())),(SEED,((),2,()))]) if cE(val(x,0),val(y,0))>=0 else mvs(SEED,SEED,[(y,((),2,())),(x,om(ONE)),(SEED,om(ONE))])
H2=lambda x,y: mvs(SEED,SEED,[(mvs(x,y,[(SEED,ONE)]),ONE),(y,ONE)])
def Hx(H):
    @lru_cache(None)
    def g(t): return c0 if t=='c' else ('rai',g(t[1])) if t[0]=='g' else H(g(t[1]),g(t[2])) if t[0]=='h' else mvs(g(t[1]),g(t[2]),[(g(t[3]),ONE)])
    return g
gc_,ggc=('g','c'),('g',('g','c')); hh=lambda x,y:('h',x,y)
for nm,H,u,v in [('by cases',H1,hh(gc_,ggc),hh(hh('c','c'),hh(hh('c',ggc),hh(gc_,'c')))),('f first',H2,hh(hh('c','c'),'c'),hh('c',('f',hh('c','c'),'c','c')))]:
    g=Hx(H); print('h',nm,': source trees embedded',emb(ts(g(u)),ts(g(v))),'terms',le(u,v),'canonical',canon(g(u))==g(u),canon(g(v))==g(v))
