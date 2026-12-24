"""Tests for swap-order. M = expressions of stage <= 2 (stage 1: p = seed; stage 2: p = q = seed), sums sorted, exponents 0; order: cmp of finite-paper 2.3.
(I)  the map M -> terms over c,g,h,f with exchange in h reflects the embedding.   (V) values of names go down; allowed terms are not lost."""
import sys, random
from functools import lru_cache, cmp_to_key
sys.setrecursionlimit(100000)
from cmp10 import cx, cs, ct
N0=()
mk=lambda xs: tuple(sorted(((x,N0) for x in xs), key=cmp_to_key(ct), reverse=True))
C=lru_cache(maxsize=None)
Z=('g','c')
MODE=''
@C
def I(u):
    if u=='S': return Z
    n,p,q,s=u
    if n==0: return ('f',I(p),I(q),L(s))
    if n==1:
        if MODE=='plain': return ('h',I(q),L(s))
        if MODE=='noh': return ('g',('f',Z,I(q),L(s)))
        return ('h',I(q),('f',Z,I(q),L(s)))
    return ('g',('f',Z,Z,L(s)))
@C
def L(s): return 'c' if not s else ('f',I(s[0][0]),'c',L(s[1:]))
@C
def esw(s,t):
    if s=='c': return True
    if t=='c': return False
    if any(esw(s,x) for x in t[1:]): return True
    if s[0]!=t[0]: return False
    if all(esw(a,b) for a,b in zip(s[1:],t[1:])): return True
    return s[0]=='h' and esw(s[1],t[2]) and esw(s[2],t[1])
@C
def eo(s,t):
    if s=='c': return True
    if t=='c': return False
    return any(eo(s,x) for x in t[1:]) or (s[0]==t[0] and all(eo(a,b) for a,b in zip(s[1:],t[1:])))
def rm(rng,d,pool):
    if d==0 or rng.random()<.15: return 'S'
    sub=lambda: rng.choice(pool) if pool and rng.random()<.5 else rm(rng,d-1,pool)
    n=rng.choice([0,0,1,1,2])
    return (n, sub() if n==0 else 'S', sub() if n<2 else 'S', mk([sub() for _ in range(rng.choice([0,0,1,1,2]))]))
def testI(rounds,seed):
    cnt=[0]*8; bad=[]
    for r in range(rounds):
        rng=random.Random(seed+r); pool=[]
        for d in (1,2,3):
            pool=list(dict.fromkeys(pool+[u for u in (rm(rng,d,pool) for _ in range(160)) if len(str(I(u)))<700]))
        us=rng.sample(pool,min(len(pool),260)); ss=[mk([rng.choice(us) for _ in range(rng.choice([1,1,2,3]))]) for _ in range(120)]
        for v in us:
            for u in us:
                cnt[0]+=1
                if esw(I(u),I(v)):
                    cnt[1]+=1
                    if cx(u,v)>0: bad.append(('A',u,v))
            for s in ss:
                cnt[4]+=1
                if esw(L(s),I(v)):
                    cnt[5]+=1
                    if cs(s,((v,N0),))>0: bad.append(('C',s,v))
        for t in ss:
            for u in us:
                cnt[2]+=1
                if esw(I(u),L(t)):
                    cnt[3]+=1
                    if cx(u,t[0][0])>0: bad.append(('B',u,t))
            for s in ss:
                cnt[6]+=1
                if esw(L(s),L(t)):
                    cnt[7]+=1
                    if cs(s,t)>0: bad.append(('D',s,t))
    return cnt,bad
# names: tuple of boxes (sym, places); place '*' or a name
W0=(('g',('*',)),('h',('*','*')),('f',('*','*','*')))
@C
def inn(t,W):
    return t=='c' or any(b[0]==t[0] and all(inn(x,W if p=='*' else p) for x,p in zip(t[1:],b[1])) for b in W)
@C
def quo(W,t):
    for k,(sy,pl) in enumerate(W):
        if sy==t[0] and all(inn(x,W if p=='*' else p) for x,p in zip(t[1:],pl)):
            new=[(sy,pl[:i]+(quo(W if pl[i]=='*' else pl[i],t[1+i]),)+pl[i+1:]) for i in range(len(pl)) if t[1+i]!='c']
            return W[:k]+tuple(new)+W[k+1:]
    raise ValueError
G=lambda xs: (0,'S','S',mk(xs))
@C
def V(W):
    A=[[],[],[],[]]
    for sy,pl in W: A[sum(p=='*' for p in pl)].append(G([V(p) for p in pl if p!='*']))
    A0=mk(A[0]+['S'])
    if not A[3]: return (0,G(A[2]),G(A[1]),A0)
    assert len(A[3])==1 and len(A[2])<=1
    if A[2]:
        assert not A[1]; return (2,'S','S',A0)
    return (1,'S',G(A[1]),A0)
def rt(rng,d):
    if d==0 or rng.random()<.2: return 'c'
    s=rng.choice('ghhf'); return (s,)+tuple(rt(rng,d-1) for _ in range({'g':1,'h':2,'f':3}[s]))
def size(W): return 1+sum(1+sum(0 if p=='*' else size(p) for p in b[1]) for b in W)
def testV(rounds,seed):
    steps=lost=down=same=0; ks=set(); mx=0
    for r in range(rounds):
        rng=random.Random(seed+r); W=W0; seq=[]; prev=None
        probe=[rt(rng,rng.choice([1,2,3,4])) for _ in range(60)]
        for n in range(rng.choice([4,8,14])):
            cand=[t for t in (rt(rng,rng.choice([1,2,2,3,4])) for _ in range(40)) if t!='c' and inn(t,W)]
            if not cand: break
            t=rng.choice(cand); W2=quo(W,t)
            for s in probe:
                if inn(s,W) and not eo(t,s) and not inn(s,W2): lost+=1
            if size(W2)>3000: break
            v=V(W2); ks.add(v[0]); mx=max(mx,size(W2)); steps+=1
            if prev is not None:
                c=cx(v,prev)
                if c>0: down+=1
                if c==0: same+=1
            W,prev=W2,v
    return dict(steps=steps,lost=lost,notdown=down,equal=same,stages=ks,maxsize=mx)
if __name__=='__main__':
    c,b=testI(12,1); print('I reflects: pairs/embedded A,B,C,D',c,'bad',len(b),b[:2])
    for m in ('plain','noh'):
        MODE=m; I.cache_clear(); L.cache_clear(); c,b=testI(4,1); print('control',m,sum(c[1::2]),'bad',len(b),min(b,key=lambda x:len(str(x))) if b else None)
    MODE=''
    print('V',testV(1500,7))
