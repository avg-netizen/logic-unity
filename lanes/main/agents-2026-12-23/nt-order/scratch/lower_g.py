"""Lower side: I from M_G into the terms over c, g, h, k, f (second place of k: a term over c, h, k). Embedded => <=. Controls as named."""
import sys, random
from sys_g import *
from functools import lru_cache
memo=lru_cache(maxsize=None)
CTL=''
def rho(u): return _rho(CTL,u)
@memo
def _rho(c,u):                          # u = seed or <0;0,q;s>
    if u==S: return ('c',)
    assert u[0]==0 and u[1]==S,u
    return (('h' if c=='onesymbol' else 'k'),_rho(c,u[2]),_sg(c,u[3]))
@memo
def _sg(c,s): return ('c',) if not s else ('h',_rho(c,s[0][0]),_sg(c,s[1:]))
z=('g',('c',))
@memo
def I(c,u):
    if u==S: return z
    n,p,q,s=u
    if n==0: return ('f',I(c,p),I(c,q),L(c,s))
    if n==1: return ('h',I(c,q),('f',z,I(c,q),L(c,s)))
    w=('f',z,z,L(c,s))
    if cmpE(q,Gam)==0: return ('g',w)
    return ('k',w,('c',) if c=='flat' else _rho(c,q))
@memo
def L(c,s): return ('c',) if not s else ('f',I(c,s[0][0]),('c',),L(c,s[1:]))
@memo
def emb(s,t):
    if any(emb(s,x) for x in t[1:]): return True
    return s[0]==t[0] and all(emb(a,b) for a,b in zip(s[1:],t[1:]))
def lab(t): return t[0] in 'chk' and all(map(lab,t[1:]))
def nt(t): return all(map(nt,t[1:])) and (t[0]!='k' or lab(t[2]))
def rl(rng,d,P):
    if d==0 or rng.random()<.2: return S
    sub=lambda: rng.choice(P) if P and rng.random()<.5 else rl(rng,d-1,P)
    return phi(sub(),[sub() for _ in range(rng.choice([0,0,1,1,2]))])
def rm(rng,d,P,Q):
    if d==0 or rng.random()<.12: return S
    sub=lambda: rng.choice(P) if P and rng.random()<.5 else rm(rng,d-1,P,Q)
    n=rng.choice([0,0,1,1,2,2,2]); s=srt([sub() for _ in range(rng.choice([0,1,1,2]))])
    return (0,sub(),sub(),s) if n==0 else (1,S,sub(),s) if n==1 else (2,S,rng.choice(Q+[Gam]),s)
def run(kind,rounds,seed,c):
    n=e=b=x=0; ex=None
    for r in range(rounds):
        rng=random.Random(seed+r); Q=[]
        for d in (1,2,3): Q=list(dict.fromkeys(Q+[u for u in (rl(rng,d,Q) for _ in range(60)) if len(str(u))<500]))
        if kind=='lab': P=rng.sample(Q,min(90,len(Q))); T=[_rho(c,u) for u in P]; x+=sum(not lab(t) or cmpE(u,Gam)>=0 for t,u in zip(T,P))
        else:
            Q=rng.sample(Q,min(12,len(Q))); P=[]
            for d in (1,2,3): P=list(dict.fromkeys(P+[u for u in (rm(rng,d,P,Q) for _ in range(50)) if len(str(u))<900]))
            P=rng.sample(P,min(90,len(P))); T=[I(c,u) for u in P]; x+=sum(not nt(t) or not inMG(u) for t,u in zip(T,P))
        for i,u in enumerate(P):
            for j,v in enumerate(P):
                n+=1
                if emb(T[i],T[j]):
                    e+=1
                    if cmpE(u,v)>0: b+=1; ex=ex or (u,v)
    return dict(pairs=n,embedded=e,false=b,outside=x)
if __name__=='__main__':
    R,sd=int(sys.argv[1]),int(sys.argv[2])
    print('labels',run('lab',R,sd,''),flush=True); print('control, one binary symbol for labels',run('lab',R,sd,'onesymbol'),flush=True)
    print('terms',run('nt',R,sd,''),flush=True); print('control, all labels equal',run('nt',R,sd,'flat'),flush=True)
