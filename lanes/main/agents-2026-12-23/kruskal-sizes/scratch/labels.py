# The trees of the exponents w^a in canonical codes: their embedding in words, and structures inside them.
import sys, random
sys.path.insert(0,'../../paper-read/scratch'); sys.dont_write_bytecode=True
from defs import *
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
@memo
def T(a): return AX([],read(1,(0,)+tg(1,pw(om(a)))))[3]            # tree of the exponent w^a
@memo
def bt(a):                                                         # a = P + w^b in normal form -> (P,b), as a binary tree; 0 -> None
    if a==O: return None
    e,n,r=a
    if r!=O:
        P,b=split(r); return (bt((e,n,P)),bt(b))
    return (bt((e,n-1,O)) if n>1 else None, bt(e))
def split(r):
    e,n,s=r
    if s!=O:
        P,b=split(s); return (e,n,P),b
    return ((e,n-1,O) if n>1 else O),e
@memo
def rd(t): return 0 if t is None else 1+rd(t[1])
@memo
def fp(P,m,Q,n):                                                   # first places with their dead tails m, n: at the root, or at a node inside Q
    return m<=n and ls(P,Q) or inn(P,m,Q)
@memo
def inn(P,m,Q): return Q is not None and (fp(P,m,Q[0],rd(Q[1])) or inn(P,m,Q[1]))
@memo
def ls(s,t):                                                       # the embedding of the trees of exponents, on binary trees
    if s is None: return True
    if t is None: return False
    return ls(s,t[0]) or ls(s,t[1]) or ls(s[1],t[1]) and fp(s[0],rd(s[1]),t[0],rd(t[1]))
def rn(d):
    a=O
    for _ in range(random.choice([0,1,1,2,2,3])): a=srt_add(a,om(rn(d-1)) if d>0 else ONE)
    return a
def srt_add(a,b): return add(a,b) if nc(add(a,b),add(b,a))>=0 else add(b,a)
def size(a): return 0 if a==O else a[1]*(1+size(a[0]))+size(a[2])
def g(a): return add(a,ONE)
def f2(a): return om(g(a))                                         # w^(a+1)
def p(x,y):                                                        # exchangeable pair
    if nc(x,y)<0: x,y=y,x
    return add(f2(x),f2(y))
L=sorted({a for a in (rn(3) for _ in range(6000)) if size(a)<=9},key=size)[:700]
M=sorted(set(L+[p(a,b) for a in L[:25] for b in L[:25]]+[f2(a) for a in L[:80]]+[om(a) for a in L]),key=size)
d=e=0
for a in M:
    for b in M:
        x=emb(T(a),T(b)); e+=x; d+=x!=ls(bt(a),bt(b))
print('exponents',len(M),'pairs embedded',e,'the rule in words differs',d,flush=True)
tw=[O]
for _ in range(5): tw.append(om(tw[-1]))                           # towers 0,1,w,w^w,...; right depth of tw[m] is m
def v(m,x):
    r=add(f2(x),om(tw[m])); assert nf(r) and size(r)==size(x)+3+m,(m,r); return r
def run(N,t0,lab=None):
    @memo
    def V(s): return t0 if s=='o' else p(V(s[1]),V(s[2])) if s[0]=='p' else (v(s[1],V(s[2])) if lab is None else add(f2(V(s[2])),om(lab[s[1]])))
    ll=(lambda i,j:i<=j) if lab is None else (lambda i,j:ls(bt(lab[i]),bt(lab[j])))
    @memo
    def le(s,t):
        if s=='o': return True
        if t=='o': return False
        if s[0]=='p' and t[0]=='p': return le(s,t[1]) or le(s,t[2]) or le(s[1],t[1]) and le(s[2],t[2]) or le(s[1],t[2]) and le(s[2],t[1])
        if t[0]=='p': return le(s,t[1]) or le(s,t[2])
        return le(s,t[2]) or s[0]=='v' and ll(s[1],t[1]) and le(s[2],t[2])
    def rt(n):
        if n<=1: return 'o'
        if random.random()<.5: return ('v',random.choice(N),rt(n-1))
        k=random.randint(1,n-1); return ('p',rt(k),rt(n-k))
    S=[rt(random.randint(1,8)) for _ in range(2000)]
    assert all(nf(V(s)) for s in S)
    pos=bad=0
    for k in range(200000):
        s,t=random.choice(S),random.choice(S)
        if ls(bt(V(s)),bt(V(t))): pos+=1; bad+=not le(s,t)
    S=S[:110]; pos2=bad2=0
    for s in S:
        for t in S:
            x=emb(T(V(s)),T(V(t))); pos2+=x; bad2+=x and not le(s,t)
    return pos,bad,pos2,bad2
print('pair and v_2,v_3,v_4: embedded, false; with the real trees:',run([2,3,4],om(tw[4])),flush=True)
print('control, v_1 too (the tail of the pair):',run([1,2,3],om(tw[4])))
A=[a for a in L if rd(bt(a))==2][:40]; t0=om(tw[4])
print('control, all labels of right depth 2:',run(range(len(A)),t0,A))
