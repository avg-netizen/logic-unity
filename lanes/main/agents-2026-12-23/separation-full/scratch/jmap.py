"""Test of the map j from the expressions of the canonical codes (HP 0) into the system M.
Expressions: None (seed) or (n,p,q,s); s a tuple of pairs (atom, exponent); exponent: () or (e, k, r) = w^e*(k+1)+r.  The comparator is that of RoadWeakBaseFinCmp."""
import sys, random
from functools import lru_cache
memo=lru_cache(maxsize=None)
sys.setrecursionlimit(100000)
def sg(a,b): return (a>b)-(a<b)
@memo
def cN(a,b):
    if a==(): return 0 if b==() else -1
    if b==(): return 1
    return cN(a[0],b[0]) or sg(a[1],b[1]) or cN(a[2],b[2])
def s3(s,x):
    if not s: return -1
    c=cE(s[0][0],x)
    return c or (0 if s[0][1]==() and len(s)==1 else 1)
def s2(u,x):
    c=cE(u[2],x)
    return s3(u[3],x) if c<0 else 1 if c>0 else (0 if not u[3] else 1)
def s1(u,x): return s2(u,x) if cE(u[1],x)<0 else 1
@memo
def cE(u,v):
    if u is None: return 0 if v is None else -1
    if v is None: return 1
    if u[0]!=v[0]: return s1(u,v) if u[0]<v[0] else -s1(v,u)
    c=cE(u[1],v[1])
    if c: return s2(u,v) if c<0 else -s2(v,u)
    c=cE(u[2],v[2])
    if c: return s3(u[3],v) if c<0 else -s3(v[3],u)
    return cC(u[3],v[3])
def ct(a,b): return cE(a[0],b[0]) or cN(a[1],b[1])
@memo
def cC(s,t):
    for a,b in zip(s,t):
        c=ct(a,b)
        if c: return c
    return sg(len(s),len(t))
# the map
def at(u): return ((u,()),)
def up(x): return (0,None,None,at(x))
@memo
def num(k): return None if k==0 else up(num(k-1))
@memo
def E(e):
    if e==(): return ()
    return (((0,None,(0,None,None,E(e[0])),at(num(e[1]))),()),)+E(e[2])
@memo
def j(i,u):
    if u is None: return None
    n,p,q,s=u
    if n>i: return (1,None,None,at(j(i+1,u)))
    return (0,up(j(i,p)),j(i,q),J(i,s))
def J(i,s): return tuple(((0,None,up(j(i,a)),E(e)),()) for a,e in s)
def srt(s): return all(ct(s[k],s[k+1])>=0 for k in range(len(s)-1))
@memo
def mo(u):
    if u is None: return True
    n,p,q,s=u
    return (n==0 or n==1 and p is None or n==2 and p is None and q is None) and mo(p) and mo(q) and srt(s) and all(e==() and mo(a) for a,e in s)
def rexp(r,d): return () if d==0 or r.random()<.35 else nfe((rexp(r,d-1),r.choice([0,0,1,2]),rexp(r,d-1)))
def nfe(e): return e if e[2]==() or cN(e[2][0],e[0])<0 else (e[0],e[1],())
def rnd(r,i,d):
    if d==0 or r.random()<.2: return None
    n=i+r.choice([0,0,0,1,1,2,3])
    s=[(rnd(r,n,d-1),rexp(r,2)) for _ in range(r.choice([0,0,1,1,2,3]))]
    from functools import cmp_to_key
    s.sort(key=cmp_to_key(ct),reverse=True)
    return (n,rnd(r,n,d-1),rnd(r,n,d-1),tuple(s))
r=random.Random(int(sys.argv[1])); N=int(sys.argv[2])
K=(2,None,None,()); G=(1,None,None,())
pool=set()
while len(pool)<N: pool.add(rnd(r,0,r.randint(0,4)))
# all small ones
ex=[(),((),0,()),((),1,()),(((),0,()),0,())]
def small(i,d):
    if d==0: return [None]
    S=small(i,d-1) if d==1 else small(i,1)
    out=[None]
    for n in (i,i+1):
        T=[x for x in S if x is None or x[0]>=n]
        for p in T:
            for q in T:
                for s in [()]+[((a,e),) for a in T for e in ex]: out.append((n,p,q,s))
    return out
sm=small(0,1); pool|=set(sm)
import itertools
deep=small(0,2); r.shuffle(deep); pool|=set(deep[:N])
P=sorted(pool,key=repr); bad=0; cnt=[0,0,0]; notM=0; big=0
for u in P:
    notM+=not mo(j(0,u)); big+=cE(j(0,u),K)>=0
    if not (srt(J(0,((u,()),)))): bad+=1
for u in P:
    for v in P:
        c=cE(u,v); cnt[c]+=1
        if cE(j(0,u),j(0,v))!=c:
            bad+=1
            if bad<5: print('BAD',u,v,c,cE(j(0,u),j(0,v)))
print('expressions',len(P),'pairs eq/gt/lt',cnt,'bad',bad,'not in M',notM,'not below K',big)
