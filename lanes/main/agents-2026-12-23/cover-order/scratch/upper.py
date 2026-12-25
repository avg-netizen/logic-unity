"""Point 2, upper side, step 3: names of sets of terms over c, n, g, h, f, k_b (b in E), with values in M_l.
Tests: (R) the relation le on terms implies the embedding of the trees; (V) W/t is a name whose value is a member of M_l and lower; no allowed term is lost."""
import sys, os, random
from functools import cmp_to_key
here=os.path.dirname(os.path.abspath(__file__)); sys.dont_write_bytecode=True
sys.path[:0]=[here+'/../../paper-read/scratch', here]
import defs as D, labrank as B, parse as P
from defs import S,O,cmpE,emb,memo
from lowmap import srt,G,one,ell,Nj,Om
from labrank import ls,rd
# ---- terms and the relation
subs=lambda t: () if isinstance(t,str) else t[2:] if t[0]=='k' else t[1:]
@memo
def syms(t): return frozenset([t[0]]).union(*[syms(x) for x in subs(t)]) if not isinstance(t,str) else frozenset(t)
def tail(r): return 'n' if r==1 else ('h','n',tail(r-1))
@memo
def le(s,t):
    if s=='c': return 'c' in syms(t)
    if s=='n': return bool(syms(t)&set('nghk'))
    if isinstance(t,str): return False
    if any(le(s,x) for x in subs(t)): return True
    if s[0]!=t[0]: return False
    if s[0]=='k': return ls(s[1],t[1]) and lng(s[2],rd(s[1]),t[2],rd(t[1]))
    return all(le(a,b) for a,b in zip(s[1:],t[1:]))
@memo
def lng(x,r,y,q): return r<=q and le(x,y) or ins(x,r,y)                      # node0(x,tail_r) into node0(y,tail_q)
@memo
def ins(x,r,y):                                                              # ... into a node inside y
    if r==0: return le(x,y)
    if isinstance(y,str): return False
    if y[0]=='h' and le(x,y[1]) and le(tail(r),y[2]): return True
    if y[0]=='k' and r<=rd(y[1]) and le(x,y[2]): return True
    return any(ins(x,r,z) for z in subs(y))
@memo
def treeE(b):
    if b is None: return P.a1
    X=treeE(b[0])
    return D.B(1,X if b[1] is None else D.B(0,X,ttail(rd(b[1])),P.a0),treeE(b[1]),P.a0)
def ttail(r): return P.a0 if r==1 else D.B(0,P.a0,ttail(r-1),P.a0)
@memo
def tree(t):
    if t=='c': return P.a2
    if t=='n': return P.a0
    if t[0]=='g': return D.B(3,P.a0,P.a0,tree(t[1]))
    if t[0]=='f': return D.B(2,*map(tree,t[1:]))
    if t[0]=='h': return D.B(0,tree(t[1]),tree(t[2]),P.a0)
    X=tree(t[2]); return D.B(1,X if t[1] is None else D.B(0,X,ttail(rd(t[1])),P.a0),treeE(t[1]),P.a0)
# ---- label ordinals as expressions below l
@memo
def atoms(o): return tuple((0,S,S,srt(atoms(t[1]))) if t[0]=='w' else (0,S,Nj(t[1]),srt(atoms(t[2]))) for t in o)
def lval(L): return ell if L.val==B.TOP else G(atoms(L.val))
# ---- names: a name is an object with a list of boxes; box = (symbol, places, label set, depth bound)
FREE='*'; CTL=''
E0=B.SF(None)
class Name:
    def __init__(s,boxes): s.b=boxes; s._v=None; s._h={}; s._q={}
    def has(s,t):
        if t not in s._h: s._h[t]=any(s.inbox(b,t) for b in s.b)
        return s._h[t]
    def inbox(s,b,t):
        y,pl,L,d=b
        if isinstance(t,str): return y==t
        if t[0]!=y: return False
        if y=='k' and not ((d is None or rd(t[1])<d) and L.has(t[1])): return False
        return all((s if p==FREE else p).has(x) for p,x in zip(pl,subs(t)))
    def m(s,b):                                                               # atoms of a box
        y,pl,L,d=b; a=[p.v() for p in pl if p!=FREE]
        if y!='k': return [G(a)]
        l=lval(L)
        return [G(a+[l,S])] if d is None else [G(a+[l])]*d
    def lev(s,l): return [b for b in s.b if sum(p==FREE for p in b[1])==l]
    def v(s):
        if s._v is None:
            A=[[a for b in s.lev(l) for a in s.m(b)] for l in range(4)]; R=srt(A[0]+[S])
            if s.lev(3) and s.lev(2):
                assert len(s.lev(3))==len(s.lev(2))==1 and s.lev(2)[0][0]=='h'
                g=[b for b in s.lev(1) if b[0]=='g']; k=[b for b in s.lev(1) if b[0]=='k']
                assert len(g)<=1 and len(k)<=1 and len(s.lev(1))==len(g)+len(k) and all(b[3] is None for b in k)
                l=lval(k[0][2]) if k else one
                q=(G([l,S]) if l!=ell else None) if g else (ell if l==ell else G([l]))
                assert q is not None and cmpE(q,ell)<=0,'no value'
                s._v=(2,S,q,R)
            elif s.lev(3): s._v=(1,S,G(A[1]),R)
            else: s._v=(0,G(A[2]),G(A[1]),R)
            for l in range(4):                                                 # every part counted is lower
                for b in s.b:
                    for p in b[1]: assert p==FREE or cmpE(p.v(),s._v)<0,'name in a box not lower'
        return s._v
    def quo(s,t):
        if t not in s._q: s._q[t]=s._quo(t)
        return s._q[t]
    def _quo(s,t):
        assert s.has(t)
        if t=='c': return Name([b for b in s.b if b[0]=='n'])
        if t=='n': return Name([b for b in s.b if b[0] in 'cf'])
        big=bool(s.lev(3) and s.lev(2)); out=[]
        for b in s.b:
            if not s.inbox(b,t): out.append(b); continue
            y,pl,L,d=b; xs=subs(t)
            for i,x in enumerate(xs):
                if y=='k':
                    r=rd(t[1])
                    if big and pl[0]==FREE:
                        N=s.cut(x,r) if r and CTL!='nocut' else s.quo(x)
                        out.append((y,(N,),E0,None))
                    else: out.append((y,((s if pl[0]==FREE else pl[0]).quo(x),),L,d))
                else: out.append((y,tuple((s if p==FREE else p).quo(x) if j==i else p for j,p in enumerate(pl)),L,d))
            if y=='k':
                r=rd(t[1]); M=L.quot(t[1])[0]
                if not isinstance(M,B.Emp): out.append((y,pl,M,d))
                if r and CTL!='nodepth' and not (big and pl[0]==FREE): out.append((y,pl,L,r))
        return Name(out)
    def cut(s,x,r):                                                            # no node inside with x at the first place and a tail >= tail_r beside it
        Q=s.quo(x); T=s.quo(tail(r)) if s.has(tail(r)) else s; out=[]
        for b in s.b:
            y,pl,L,d=b
            if y=='h' and pl==(FREE,FREE): out+=[(y,(Q,FREE),None,None),(y,(FREE,T),None,None)]
            elif y=='k' and pl==(FREE,): out+=[(y,pl,L,r),(y,(Q,),E0,None)]
            else: out.append(b)
        return Name(out)
W0=Name([('c',(),None,None),('n',(),None,None),('g',(FREE,),None,None),('h',(FREE,FREE),None,None),('f',(FREE,)*3,None,None),('k',(FREE,),E0,None)])
def inMl(u):
    if u==S: return True
    n,p,q,s=u
    return (n==0 or p==S and (n==1 or n==2 and cmpE(q,ell)<=0)) and inMl(p) and inMl(q) and all(inMl(a) for a,e in s)
def rX(rng,n):
    if n<=1: return rng.choice('cn')
    y=rng.choice('gghhfkkk')
    if y=='k': return ('k',B.rt(rng,rng.choice([0,0,1,1,2,3])),rX(rng,n-1))
    k={'g':1,'h':2,'f':3}[y]; return (y,)+tuple(rX(rng,max(1,(n-1)//k+rng.randint(-1,1))) for _ in range(k))
def good(t):                                                                   # terms of the canonical trees: only n itself has no c; n without g,h,k,n: over c,f
    if t=='n': return True
    if t=='c': return True
    if t[0]=='g': return good(t[1]) and t[1]!='n' and t[1][0] not in 'hk'
    if t[0]=='f': return all(map(good,t[1:])) and all(x!='n' and x[0] not in 'hk' for x in t[1:3])
    return all(x!='n' and good(x) for x in subs(t))
def terms(rng,n):
    out=[]
    while len(out)<n:
        t=rX(rng,rng.randint(1,7))
        if good(t): out.append(t)
    return out
def testR(rounds,seed):
    n=e=b=0
    for r in range(rounds):
        rng=random.Random(seed+r); Ts=terms(rng,60); Tr=[tree(t) for t in Ts]
        for i,s in enumerate(Ts):
            for j,t in enumerate(Ts):
                n+=1
                if le(s,t): e+=1; b+=not emb(Tr[i],Tr[j])
    return n,e,b
def codes(rng,n):                                                              # terms of random canonical codes
    out=[]
    while len(out)<n:
        p=D.canon(P.rsrc(rng,3))
        if len(str(p))<900: out.append(P.pP(D.sh(p)))
    return out
def tails(rng,n):                                                              # few arguments, labels inside labels: tails matter
    xs=['c',('g','c'),('f','c','c','n'),('f','c','c','c'),('h','c','c'),('h','c',('h','c','c'))]; bs=[B.rt(rng,rng.choice([1,2,2,3])) for _ in range(4)]; out=[]
    bs+=[(b,B.rt(rng,rng.choice([0,0,1]))) for b in bs]
    while len(out)<n:
        x=rng.choice(xs)
        for _ in range(rng.choice([1,1,2,2,3])): x=('k',rng.choice(bs),x) if rng.random()<.75 else ('h',rng.choice(xs),x) if rng.random()<.5 else ('f','c','c',x)
        out.append(x)
    return out
def testV(rounds,seed,L=4,src=None):
    st=bad=out=al=lost=0
    for r in range(rounds):
        rng=random.Random(seed+r); pool=(src or terms)(rng,70); W=Name(W0.b); seq=[]; old=None
        for _ in range(L):
            c=[x for x in pool if x!='c' and not any(le(s,x) for s in seq)]
            if not c: break
            t=rng.choice(c)
            if not W.has(t): lost+=1; break
            W=W.quo(t); v=W.v(); seq.append(t); st+=1; out+=not inMl(v)
            if old is not None: bad+=not cmpE(v,old)<0
            old=v
            for x in pool:
                if not any(le(s,x) for s in seq): al+=1; lost+=not W.has(x)
    return 'steps',st,'not down',bad,'outside M_l',out,'allowed',al,'lost',lost
if __name__=='__main__':
    N,sd,L=map(int,sys.argv[1:4])
    print('(R) pairs, le, not embedded:',testR(N,sd),flush=True)
    print('(V)',testV(N,sd,L),flush=True)
    print('(V) terms of canonical codes',testV(N,sd,L,codes),flush=True)
    print('(V) terms where tails matter',testV(N,sd,L,tails),flush=True)
    for CTL in ('nocut','nodepth'): print('control',CTL,testV(N,sd,L,tails),flush=True)
