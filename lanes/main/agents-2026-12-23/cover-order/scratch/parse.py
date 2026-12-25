"""Point 2, upper side, step 1: the trees of canonical sources are terms: P ::= c | g P | f(P,P,X);  X ::= n | P | h(X,X) | k_b(X), b a binary tree (exponent w^b).
tail_r = node 0 chain: tail_1 = a0, tail_(r+1) = one of the shapes found.  Checked: second place of node 1 is the tree of w^b; the tail beside X depends only on rd b."""
import sys, os, random
here=os.path.dirname(os.path.abspath(__file__)); sys.dont_write_bytecode=True
sys.path[:0]=[here+'/../../paper-read/scratch']
from defs import *
from collections import Counter
a0,a1,a2=A[0],A[1],A[2]
TAIL={}                                            # rd -> set of tails seen
def rdb(b): return 0 if b is None else 1+rdb(b[1])
@memo
def pE(E):                                          # tree of an exponent w^b -> b
    if E==a1: return None
    assert E[0]=='b' and E[1]==1 and E[4]==a0,E
    b=pE(E[3])
    if b is None: return (pE(E[2]),None)
    Y=E[2]; assert Y[0]=='b' and Y[1]==0 and Y[4]==a0,Y
    TAIL.setdefault(rdb(b),set()).add(Y[3]); return (pE(Y[2]),b)
@memo
def pP(t):
    if t==a2: return 'c'
    if t[1]==3: assert t[2]==t[3]==a0; return ('g',pP(t[4]))
    assert t[1]==2; return ('f',pP(t[2]),pP(t[3]),pX(t[4]))
@memo
def pX(t):
    if t==a0: return 'n'
    if t==a2 or t[1] in(2,3): return pP(t)
    if t[1]==0: assert t[4]==a0; return ('h',pX(t[2]),pX(t[3]))
    assert t[1]==1 and t[4]==a0; b=pE(t[3])
    if b is None: return ('k',b,pX(t[2]))
    Y=t[2]; assert Y[0]=='b' and Y[1]==0 and Y[4]==a0,Y
    TAIL.setdefault(rdb(b),set()).add(Y[3]); return ('k',b,pX(Y[2]))
def rexp(rng,d):
    x=O
    for _ in range(rng.choice([0,1,1,2]) if d else 0):
        y=om(rexp(rng,d-1)); x=add(x,y) if nc(add(x,y),add(y,x))>=0 else add(y,x)
    return x
def rsrc(rng,d):
    if d==0 or rng.random()<.15: return S
    if rng.random()<.2: return R(rsrc(rng,d-1))
    n=rng.choice([0,1,1,2,3]); s=[(rng.choice([None,1,1,1]) and ev(rsrc(rng,d-1),0),rexp(rng,rng.choice([0,1,2,4]))) for _ in range(n)]
    kids=[S if o is None else rsrc(rng,d-1) for o,e in s]
    return M(rsrc(rng,d-1),rsrc(rng,d-1),kids,digits(n,0,s))
if __name__=='__main__':
    rng=random.Random(5); n=0
    while n<int(sys.argv[1]):
        p=canon(rsrc(rng,3))
        if len(str(p))>3000: continue
        pP(sh(p)); n+=1
    print('canonical trees parsed',n); 
    for r in sorted(TAIL): print('depth',r,'tails',len(TAIL[r]),[str(x).replace("'",'') for x in list(TAIL[r])[:3]])
    # every part other than n contains c; no part n under g, k or in the first two places of f; n beside h?
    rng=random.Random(9); n=0; cnt=Counter()
    def has(t): return t=='c' or not isinstance(t,str) and any(has(x) for x in (t[2:] if t[0]=='k' else t[1:]))
    def walk(t):
        if isinstance(t,str): return
        assert has(t)
        for i,x in enumerate(t[2:] if t[0]=='k' else t[1:]):
            if x=='n': cnt[t[0],i]+=1
            walk(x)
    while n<int(sys.argv[1]):
        p=canon(rsrc(rng,3))
        if len(str(p))>3000: continue
        walk(pP(sh(p))); n+=1
    print('parts other than n without c: 0; places of n:',dict(cnt))
