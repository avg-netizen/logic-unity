"""Two systems of expressions <n;p,q;s>, exponents 0, comparator cmp of the canonical codes on all expressions.
F: <0;p,q;s>, <1;0,q;s>, <2;0,q;s> (q any), <3;0,0;s>, for all terms over c, g, h, k, f.
K: <n;p,q;s> with n <= 3, p, q any, and w_i = <4;0,0;[0]*i>, i = 0, 1, 2, for the trees with four symbols of three places and four constants (KT(Sigma)).
Lower side: map into terms; embedded => <=. Upper side: names W for sets of terms; W/t goes down in value; nothing allowed is lost."""
import sys, os, random
from functools import lru_cache, cmp_to_key
sys.dont_write_bytecode=True; here=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[here+'/../../paper-read/scratch']
import defs as D
from defs import S,O,cmpE
memo=lru_cache(maxsize=None)
def srt(xs): return tuple(sorted(((x,O) for x in xs), key=cmp_to_key(D.cT), reverse=True))
at=lambda s:[x[0] for x in s]
G=lambda xs:(0,S,S,srt(xs))
one=G([])
def inF(u): return u==S or (u[0]==0 or u[0] in(1,2) and u[1]==S or u[0]==3 and u[1]==u[2]==S) and all(map(inF,[u[1],u[2]]+at(u[3])))
WI=[(4,S,S,srt([S]*i)) for i in range(4)]
def inK(u): return u==S or u in WI[:3] or u[0]<=3 and all(map(inK,[u[1],u[2]]+at(u[3])))
@memo
def emb(s,t): return any(emb(s,x) for x in t[1:]) or s[0]==t[0] and all(emb(a,b) for a,b in zip(s[1:],t[1:]))
# ---- lower
c=('c',); z=('g',c)
@memo
def IF(m,u):
    if u==S: return z
    n,p,q,s=u
    if n==0: return ('f',IF(m,p),IF(m,q),LF(m,s))
    if n==3: return ('g',('f',z,z,LF(m,s)))
    r=('f',z,IF(m,q),LF(m,s))
    return ('h' if n==1 or m=='onesymbol' else 'k', z if m=='nomark' else IF(m,q), r)
@memo
def LF(m,s): return c if not s else ('f',IF(m,s[0][0]),c,LF(m,s[1:]))
@memo
def IK(m,u):
    if u==S: return ('b1',('a0',),('a0',),('a0',))
    if u in WI: return ('a1',) if m=='sameconst' else ('a%d'%(1+WI.index(u)),)
    n,p,q,s=u
    return ('b0' if m=='onesymbol' else 'b%d'%n, IK(m,p), IK(m,q), LK(m,s))
@memo
def LK(m,s): return ('a0',) if not s else ('b0',IK(m,s[0][0]),('a0',),LK(m,s[1:]))
def rx(rng,d,P,sy):
    if d==0 or rng.random()<.12: return S if sy=='F' or rng.random()<.6 else rng.choice(WI[:3])
    sub=lambda: rng.choice(P) if P and rng.random()<.5 else rx(rng,d-1,P,sy)
    n=rng.choice([0,0,1,1,2,2,3]); s=srt([sub() for _ in range(rng.choice([0,0,1,1,2]))])
    if sy=='K': return (n,sub(),sub(),s)
    return (0,sub(),sub(),s) if n==0 else (n,S,sub() if n<3 else S,s)
def lower(sy,m,rounds,seed):
    I=IF if sy=='F' else IK; n=e=b=x=0
    for r in range(rounds):
        rng=random.Random(seed+r); P=[]
        for d in (1,2,3): P=list(dict.fromkeys(P+[u for u in (rx(rng,d,P,sy) for _ in range(60)) if len(str(u))<700]))
        P=rng.sample(P,min(100,len(P))); T=[I(m,u) for u in P]; x+=sum(not (inF if sy=='F' else inK)(u) for u in P)
        for i,u in enumerate(P):
            for j,v in enumerate(P):
                n+=1
                if emb(T[i],T[j]): e+=1; b+=cmpE(u,v)>0
    return dict(pairs=n,embedded=e,false=b,outside=x)
# ---- upper
class W:
    def __init__(s,b): s.b=b; s.v=None; s.m={}
    def has(s,t):
        if t not in s.m: s.m[t]=any(s.inb(b,t) for b in s.b)
        return s.m[t]
    def inb(s,b,t): return t[0]==b[0] and all((s if p=='*' else p).has(x) for p,x in zip(b[1:],t[1:]))
    def quot(s,t):
        if t==c: return W([])
        out=[]
        for b in s.b:
            if not s.inb(b,t): out.append(b); continue
            out+=[b[:i]+((s if b[i]=='*' else b[i]).quot(t[i]),)+b[i+1:] for i in range(1,len(b))]
        return W(out if any('*' not in b[1:] for b in out) else [])      # without a box that has no free place there is no term
    def val(s,sy,m):
        if s.v is None:
            A=[[],[],[],[]]
            for b in s.b: A[sum(p=='*' for p in b[1:])].append(G([p.val(sy,m) for p in b[1:] if p!='*']))
            R=srt(A[0]+[S]); a3,a2=len(A[3]),len(A[2])
            if sy=='K' and a3==4: s.v=WI[0 if m=='noconst' else len(A[0])-1]
            elif sy=='K': s.v=(a3,G(A[2]),G(A[1]),R)
            elif not a3: s.v=(0,G(A[2]),G(A[1]),R)
            else:
                assert a3==1 and a2<=2 and not(a2==2 and A[1])
                s.v=(3,S,S,R) if a2==2 and m!='nostage3' else (1+min(a2,1),S,G(A[1]),R)
        return s.v
def start(sy): return W([('c',),('g','*'),('h','*','*'),('k','*','*'),('f','*','*','*')] if sy=='F' else [('a%d'%i,) for i in range(4)]+[('b%d'%i,'*','*','*') for i in range(4)])
AR={'g':1,'h':2,'k':2,'f':3}
def rt(rng,d,P,sy):
    if d==0 or rng.random()<.15: return c if sy=='F' else ('a%d'%rng.randrange(4),)
    y=rng.choice('gghhkkf') if sy=='F' else 'b%d'%rng.randrange(4)
    return (y,)+tuple(rng.choice(P) if P and rng.random()<.5 else rt(rng,d-1,P,sy) for _ in range(AR.get(y,3)))
def size(t): return 1+sum(map(size,t[1:]))
def nboxes(w,seen):
    if id(w) in seen: return 0
    seen.add(id(w)); return len(w.b)+sum(nboxes(p,seen) for b in w.b for p in b[1:] if p!='*')
def upper(sy,m,rounds,seed,steps):
    st=nd=out=al=lost=cut=0; ins=inF if sy=='F' else inK
    for r in range(rounds):
        rng=random.Random(seed+r); P=[]
        for d in (1,2,3): P=list(dict.fromkeys(P+[t for t in (rt(rng,d,P,sy) for _ in range(90)) if size(t)<(18 if sy=='F' else 20)]))
        X=start(sy); assert all(X.has(t) for t in P); cur=[t for t in P if len(t)>1 or sy=='K']; v=None
        for k in range(steps):
            pool=cur
            if sy=='K' and k<2 and rng.random()<.5: pool=[t for t in cur if len(t)==1] or pool
            if not pool: break
            t=rng.choice(pool); Y=X.quot(t)
            if nboxes(Y,set())>4000: cut+=1; break
            if m=='lose' and len(Y.b)>1: Y=W(Y.b[:-1])
            w=Y.val(sy,m); st+=1; nd+=v is not None and cmpE(w,v)>=0; out+=not ins(w)
            cur=[s for s in cur if not emb(t,s)]; al+=len(cur); lost+=sum(not Y.has(s) for s in cur); X,v=Y,w
    return dict(steps=st,not_down=nd,outside=out,allowed=al,lost=lost,cut=cut)
def mgam(rng,d,P):                      # M_Gamma
    Gam=(0,one,S,()); u=rx(rng,d,P,'F')
    if u!=S and u[0]==3: u=(2,S,Gam,u[3])
    if u!=S and u[0]==2 and cmpE(u[2],Gam)>0: u=(2,S,Gam,u[3])
    return u
def inG(u): return u==S or inF(u) and u[0]<3 and (u[0]<2 or cmpE(u[2],(0,one,S,()))<=0) and all(map(inG,[u[1],u[2]]+at(u[3])))
def below(rounds,seed):
    """all of M_Gamma below <2;0,G([Gam,0]);[]> in F; all of F below <3;0,G([]);[]> in K"""
    Gam=(0,one,S,()); k1=(2,S,G([Gam,S]),()); k2=(3,S,one,()); assert inF(k1) and not inG(k1) and inK(k2) and not inF(k2)
    n=[0,0]; bad=[0,0]
    for r in range(rounds):
        rng=random.Random(seed+r); P=[]; Q=[]
        for d in (1,2,3,4):
            P=list(dict.fromkeys(P+[u for u in (mgam(rng,d,P) for _ in range(150)) if inG(u) and len(str(u))<900])); Q=list(dict.fromkeys(Q+[u for u in (rx(rng,d,Q,'F') for _ in range(150)) if len(str(u))<900]))
        n[0]+=len(P); n[1]+=len(Q); bad[0]+=sum(cmpE(u,k1)>=0 for u in P); bad[1]+=sum(cmpE(u,k2)>=0 for u in Q)
    return dict(M_Gamma=n[0],not_below=bad[0],F=n[1],not_below_=bad[1])
if __name__=='__main__':
    a,b,sd=map(int,sys.argv[1:4])
    for sy,ctl in (('F',['','nomark','onesymbol']),('K',['','onesymbol','sameconst'])):
        for m in ctl: print(sy,'lower',m or '-',lower(sy,m,a,sd),flush=True)
    for sy,ctl in (('F',['','nostage3','lose']),('K',['','noconst','lose'])):
        for m in ctl: print(sy,'upper',m or '-',upper(sy,m,b,sd,4),flush=True)
    print('below',below(a,sd))
