"""Point 2, lower side. M_l = expressions from the seed by <0;p,q;s>, <1;0,q;s>, <2;0,q;s> with q <= l, all exponents 0; l = <0;0,Om;[]>, Om = <0;0,0;[one]>.
(1) R: expressions below l -> exponents below eps_0, by terms over o, p (pair, places exchangeable), v_m: tree of R u in tree of R v => u <= v.
(2) the map of M_l into canonical sources: tree in tree => <=, sources canonical.  Controls as named."""
import sys, os, random
from functools import cmp_to_key
here=os.path.dirname(os.path.abspath(__file__)); sys.dont_write_bytecode=True
sys.path[:0]=[here+'/../../paper-read/scratch', here+'/../../swap-order/scratch']
import defs as D
from defs import S,O,ONE,om,M,memo,cmpE,cS,ev,canon,sh,emb,digits,add,nc,nf,AX,read,tg,pw
Rs=D.R
def srt(xs): return tuple(sorted(((x,O) for x in xs), key=cmp_to_key(D.cT), reverse=True))
G=lambda xs:(0,S,S,srt(xs))
one=G([]); Om=G([one]); ell=(0,S,Om,())
def Nj(j): return S if j==0 else G([S]*(j-1))
IDX={Nj(j):j for j in range(12)}
# exponents
def g1(x): return add(x,ONE)
def f2(x): return om(g1(x))
def pair(x,y):
    if nc(x,y)<0: x,y=y,x
    r=add(f2(x),f2(y)); assert nf(r); return r
tw=[O]
for _ in range(20): tw.append(om(tw[-1]))
t0=pair(O,O)
MODE=''
def vm(m,x):
    if MODE=='notail': return add(f2(pair(x,tw[m])),om(tw[2]))
    r=add(f2(pair(x,tw[m])),om(tw[m])); assert nf(r); return r
def Re(u): return _re(MODE,u)
@memo
def _re(mode,u):                                  # u = seed or <0;0,N_j;s>
    if u==S: return t0
    assert u[0]==0 and u[1]==S and u[2] in IDX,u
    return vm(IDX[u[2]]+3,Su(u[3]))
def Su(s): return t0 if not s else pair(vm(2,Re(s[0][0])),Su(s[1:]))
@memo
def TE(a): return AX([],read(1,(0,)+tg(1,pw(om(a)))))[3]   # tree of the exponent w^a
def rl(rng,d,pool,J=4):                                   # random expression below l
    if d==0 or rng.random()<.15: return S
    return (0,S,Nj(rng.choice([0,0,1,1,2,3,J])),srt([rng.choice(pool) if pool and rng.random()<.6 else rl(rng,d-1,pool,J) for _ in range(rng.choice([0,1,1,2,2]))]))
def size(a): return 0 if a==O else a[1]*(1+size(a[0]))+size(a[2])
def pools(rng,rounds,k,cap):
    p=[]
    for d in (1,2,3): p=list(dict.fromkeys(p+[u for u in (rl(rng,d,p) for _ in range(k)) if size(Re(u))<cap]))
    return p
def test1(rounds,seed,cap=220):
    n=e=b=0; bad=None
    for r in range(rounds):
        rng=random.Random(seed+r); P=pools(rng,3,60,cap); P=rng.sample(P,min(70,len(P))); I=[TE(Re(u)) for u in P]
        for i,u in enumerate(P):
            assert cmpE(u,ell)<0
            for j,v in enumerate(P):
                n+=1
                if emb(I[i],I[j]):
                    e+=1
                    if cmpE(u,v)>0: b+=1; bad=bad or (u,v)
    return n,e,b,bad
# (2)
z=Rs(M(S,S,[],[]))                                # g(c), read at the right stage below
E0=M(S,S,[],[])
KM=''
def kterm(q,x):
    a=_re('',q)
    if KM=='flat': a=O
    e=om(om(g1(a)))
    return M(S,S,[x],digits(1,0,((S,e),)))
def F(x,y,w): return M(x,y,[w],(0,1))
def H(n,a,b):
    if cmpE(ev(a,n),ev(b,n))<0: a,b=b,a
    return M(S,S,[a,b],(0,1))
def Iu(u): return _iu(KM,0,u)
@memo
def _iu(km,n,u):
    if u==S: return Rs(E0)
    st,p,q,s=u; Z=Rs(E0)
    if st==0: return F(_iu(km,n,p),_iu(km,n,q),_ls(km,n,s))
    if st==1: return H(n,_iu(km,n,q),F(Z,_iu(km,n,q),_ls(km,n,s)))
    c=cmpE(q,ell); assert c<=0
    if c==0: return Rs(F(Z,Z,_ls(km,n+1,s)))
    return kterm(q,F(Z,Z,_ls(km,n,s)))
@memo
def _ls(km,n,s): return E0 if not s else F(_iu(km,n,s[0][0]),E0,_ls(km,n,s[1:]))
def rm(rng,d,pool,lab):
    if d==0 or rng.random()<.12: return S
    sub=lambda: rng.choice(pool) if pool and rng.random()<.5 else rm(rng,d-1,pool,lab)
    n=rng.choice([0,0,1,1,2,2,2,2]); s=srt([sub() for _ in range(rng.choice([0,1,1,2]))])
    return (0,sub(),sub(),s) if n==0 else (1,S,sub(),s) if n==1 else (2,S,rng.choice(lab+[ell]),s)
def test2(rounds,seed):
    n=c=e=b=0; bad=None; tot=0
    for r in range(rounds):
        rng=random.Random(seed+r); lab=[u for u in pools(rng,2,14,60)]; lab=rng.sample(lab,min(7,len(lab)))
        P=[]
        for d in (1,2,3): P=list(dict.fromkeys(P+[u for u in (rm(rng,d,P,lab) for _ in range(40)) if len(str(Iu(u)))<2600]))
        P=rng.sample(P,min(60,len(P))); I=[Iu(u) for u in P]; tot+=len(P); c+=sum(canon(x)==x for x in I); T=[sh(x) for x in I]
        for i,u in enumerate(P):
            for j,v in enumerate(P):
                n+=1
                if emb(T[i],T[j]):
                    e+=1
                    if cmpE(u,v)>0: b+=1; bad=bad or (u,v)
    return n,e,b,'sources',tot,'canonical',c,bad
if __name__=='__main__':
    R,sd=int(sys.argv[1]),int(sys.argv[2])
    print('(1) pairs, embedded, false:',test1(R,sd),flush=True)
    MODE='notail'; print('(1) control, v_m without its tail:',str(test1(R,sd))[:90],flush=True); MODE=''
    print('(2) pairs, embedded, false:',test2(R,sd),flush=True)
    KM='flat'; print('(2) control, all labels equal:',str(test2(R,sd))[:90],flush=True)
