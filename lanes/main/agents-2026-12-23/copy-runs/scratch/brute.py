# all plays by brute force, against the value of "smallest name first"; names below w^3 as coefficient tuples (highest first)
import sys
from functools import lru_cache
sys.setrecursionlimit(10**6)
W=int(sys.argv[1]) if len(sys.argv)>1 else 0   # 0: true sequence w[n]=2^(n+1); 1: slow toy sequence w[n]=n+1
def seq(n): return 2**(n+1) if W==0 else n+1
Z=(0,0,0)
def lim(u): return u!=Z and u[2]==0
def fs(u,n):
    a,b,c=u
    if c: return (a,b,c-1)
    if b: return (a,b-1,seq(n))
    return (a-1,seq(n),0)
CAP=60
class Big(Exception): pass
def val(u,n,B):
    if n>CAP: raise Big
    if u==Z: return n+1
    if lim(u) and not B: return val(fs(u,n),n,B)
    x=fs(u,n);m=n+1
    for _ in range(n+1): m=val(x,m,B)
    return m
def chain(l,k,B):
    for u in l: k=val(u,k,B)
    return k
N=[0]
def ends(s,k,B,memo):
    key=(s,k)
    if key in memo: return memo[key]
    if not s: return frozenset([k])
    N[0]+=1
    if N[0]>200000: raise Big
    if k>CAP: raise Big
    r=set()
    for i,u in enumerate(s):
        if i and s[i-1]==u: continue
        t=s[:i]+s[i+1:]
        if u==Z: r|=ends(t,k+1,B,memo)
        elif lim(u) and not B: r|=ends(tuple(sorted(t+(fs(u,k),))),k,B,memo)
        else: r|=ends(tuple(sorted(t+(fs(u,k),)*(k+1))),k+1,B,memo)
    memo[key]=frozenset(r); return memo[key]
import itertools
names=[(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(0,2,0),(1,0,0)]
ok=big=0
for B in (False,True):
    for r in (1,2,3):
        for s in itertools.combinations_with_replacement(names,r):
            for k in (0,1,2):
                N[0]=0
                try: v=chain(s,k,B); e=ends(s,k,B,{})
                except Big: big+=1; continue
                ok+=1
                assert max(e)==v,(s,k,B,max(e),v)
                if any(lim(u) or u[1] for u in s): print('B' if B else 'A',s,k,'least',min(e),'greatest',v)
print('agree',ok,'over the cap',big)
