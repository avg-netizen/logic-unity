"""Upper side: names W for sets of terms over c, g, h, k, f (labels over c, h, k); W/t; values in M_G go down; nothing allowed is lost.
Name = tuple of boxes. Box = (symbol, places, label set or None); a place is '*' or a name. Label set = (ranked set, list of maps from the labels)."""
import sys, random
from sys_g import *
from lower_g import emb
class Lb:                               # LAB / b / b' ...
    def __init__(s,X,fs): s.X,s.fs=X,fs
    def code(s,b):
        for X,t,f in s.fs:
            if X.leq(t,b): return None
            b=f(b)
        return (b,)
    def quot(s,b):
        t=s.code(b)[0]; Y,f=s.X.quot(t); return Lb(Y,s.fs+[(s.X,t,f)])
    def val(s): return s.X.val()
    def top(s): return not s.fs
L0=Lb(LAB,[])
def tl(b): return 'c' if b[0]=='c' else (b[0],tl(b[1]),tl(b[2]))
class W:
    def __init__(s,boxes): s.b=boxes; s.v=None; s.m={}
    def has(s,t):
        if t not in s.m: s.m[t]=any(s.inb(b,t) for b in s.b)
        return s.m[t]
    def inb(s,b,t):
        sy,pl,L=b
        if t[0]!=sy: return False
        if sy=='k': return (s if pl[0]=='*' else pl[0]).has(t[1]) and L.code(tl(t[2])) is not None
        return all((s if p=='*' else p).has(x) for p,x in zip(pl,t[1:]))
    def quot(s,t):
        if t[0]=='c': return W([])
        out=[]
        for b in s.b:
            if not s.inb(b,t): out.append(b); continue
            sy,pl,L=b
            for i,p in enumerate(pl): out.append((sy,pl[:i]+((s if p=='*' else p).quot(t[i+1]),)+pl[i+1:],L))
            if sy=='k': out.append((sy,pl,L.quot(tl(t[2]))))
        return W(out)
    def val(s):
        if s.v is not None: return s.v
        A={0:[],1:[],2:[],3:[]}
        for sy,pl,L in s.b:
            f=sum(p=='*' for p in pl); A[f].append(G([p.val() for p in pl if p!='*']+([] if L is None else L.val()+([S] if f else []))))
        R=srt(A[0]+[S])
        if not A[3]: v=(0,G(A[2]),G(A[1]),R)
        elif not A[2]: v=(1,S,G(A[1]),R)
        else:
            g=[b for b in s.b if b[0]=='g' and b[1]==('*',)]; k=[b for b in s.b if b[0]=='k' and b[1]==('*',)]
            assert len(A[3])==len(A[2])==1 and len(g)<=1 and len(k)<=1 and len(g)+len(k)==len(A[1])
            top=bool(k) and k[0][2].top(); assert not(top and g)
            v=(2,S,Gam if top else G((k[0][2].val() if k else [])+([S] if g else [])),R)
        s.v=v; return v
def start(): return W([('c',(),None),('g',('*',),None),('h',('*','*'),None),('f',('*',)*3,None),('k',('*',),L0)])
def rlb(rng,d): return ('c',) if d==0 or rng.random()<.3 else (rng.choice('hk'),rlb(rng,d-1),rlb(rng,d-1))
def rt(rng,d,P):
    if d==0 or rng.random()<.15: return ('c',)
    sub=lambda: rng.choice(P) if P and rng.random()<.5 else rt(rng,d-1,P)
    s=rng.choice('gghhkkkf')
    return ('g',sub()) if s=='g' else ('h',sub(),sub()) if s=='h' else ('f',sub(),sub(),sub()) if s=='f' else ('k',sub(),rlb(rng,2))
def size(t): return 1+sum(map(size,t[1:]))
def run(rounds,seed,steps):
    st=nd=out=al=lost=0
    for r in range(rounds):
        rng=random.Random(seed+r); P=[]
        for d in (1,2,3): P=list(dict.fromkeys(P+[t for t in (rt(rng,d,P) for _ in range(80)) if size(t)<22]))
        X=start(); cur=[t for t in P if t[0]!='c']; v=None
        assert all(X.has(t) for t in P)
        for k in range(steps):
            if not cur: break
            t=rng.choice(cur); Y=X.quot(t); w=Y.val(); st+=1
            if v is not None and cmpE(w,v)>=0: nd+=1
            if not inMG(w): out+=1
            cur=[s for s in cur if not emb(t,s)]; al+=len(cur); lost+=sum(not Y.has(s) for s in cur)
            X,v=Y,w
    return dict(steps=st,not_down=nd,outside_MG=out,allowed=al,lost=lost)
if __name__=='__main__': print(run(*map(int,sys.argv[1:4])),flush=True)
