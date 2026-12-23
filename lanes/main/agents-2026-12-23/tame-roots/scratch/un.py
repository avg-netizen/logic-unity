# valid tapes, calls, heuristic ranks below w^w, completed form, the old scan
import itertools,sys
from functools import lru_cache
from bp import base,copied,case,M,fe,suitable,fullcomp,steps
sys.setrecursionlimit(10**6)
def rows(i):
    out=[]
    for k in range(1,i+1):
        for s in itertools.combinations(range(0,i),k):
            n=k+2
            for l in steps(n): out.append((s+(i,i+1),l))
    return out
def tapes(n):
    for t in itertools.product(*[rows(i) for i in range(3,n+1)]): yield base+t
def E(p,m):
    t=p[-1][0];a=fe(t,3);q=p[:-1]
    for _ in range(m):
        q=copied(q+(((a,len(q)+1,len(q)+2),1),))
        if q is None:return None
    return q
@lru_cache(None)
def step(p,j):
    c=case(p)
    if c=='zero':return None
    if c in('del','successor'):return p[:-1] if j==0 else None
    if c=='M':return M(p) if j==0 else None
    return E(p,j+1)
def comp(p):
    q=p
    for k in reversed(range(len(p))):
        if suitable(p[k][0]): q=fullcomp(q,k+1)
    return q
def stable(p): return comp(p)==p
class Hard(Exception):pass
D=8
def add1(a): return a[:-1]+(a[-1]+1,)
def sup(v):   # values, increasing tuples (highest first, length D)
    if v[-1]==v[0]: return v[0]
    if v[-1]==v[-2]:
        return v[-1] if all(x<=v[-1] for x in v) else None
    d=next(i for i in range(D) if v[-1][i]!=v[-2][i])
    if v[-2][:d]!=v[-3][:d] or v[-1][d]<=v[-2][d]<=v[-3][d]-1: raise Hard
    if v[-2][d]==v[-3][d] : raise Hard
    if d==0: raise Hard
    return v[-1][:d-1]+(v[-1][d-1]+1,)+(0,)*(D-d)
N=[0]
memo={}
def rank(p):
    chainp=[]
    n=0;q=p
    while q not in memo:
        c=case(q)
        if c=='zero': memo[q]=(0,)*D;break
        if len(q)>400 or len(chainp)>4000: raise Hard
        if c=='limit':
            if len(memo)>400000: raise Hard
            memo[q]=sup([rank(step(q,j)) for j in range(4)]);break
        chainp.append((q,c)); q=step(q,0)
    r=memo[q]
    for q,c in reversed(chainp):
        if c=='successor': r=add1(r)
        memo[q]=r
    return r
def show(p): return ' '.join('(%s)/%d'%(','.join(map(str,r)),l) for r,l in p[2:])
def sr(a):
    s=[]
    for i,c in enumerate(a):
        e=D-1-i
        if c: s.append(str(c) if e==0 else ('w' if e==1 else 'w^%d'%e)+('*%d'%c if c>1 else ''))
    return '+'.join(s) or '0'
def scan(k,P,Q,xs,ys):
    while True:
        if k==0: return len(P)<len(Q)
        k-=1
        if len(P)<len(Q):
            if not ys: return True
            Q=step(Q,ys[0]) or Q; ys=ys[1:]
        elif len(Q)<len(P):
            if not xs: return False
            P=step(P,xs[0]) or P; xs=xs[1:]
        else:
            if not xs: return False
            if not ys: return drops(P,xs)
            P=step(P,xs[0]) or P;Q=step(Q,ys[0]) or Q;xs=xs[1:];ys=ys[1:]
def drops(P,xs):
    # BOPathLive.drops, only for successor/other; looked up below
    return True
