# States: strictly increasing maps f:[0,c]->[0,c]+{INF} (INF = "above c"), f(x)>=x, not the identity on [0,c].
# Step f -> f' iff there is such g (not identity) with f'(f(x)) = f(g(x)) whenever f(x)<=c,
# and (law K) crit f' = f(crit g).  A cycle = a chain with bounded critical points.
import sys, itertools
from functools import lru_cache
def maps(c):
    INF=c+1; out=[]
    def rec(p):
        if len(p)==c+1: out.append(tuple(p)); return
        x=len(p); lo=max(x,(p[-1]+1) if p else 0)
        if p and p[-1]==INF: rec(p+[INF]); return
        for v in range(lo,INF+1): rec(p+[v])
    rec([]); return [f for f in out if f!=tuple(range(c+1))]
def crit(f): return next(i for i,v in enumerate(f) if v!=i)
def run(c,K):
    INF=c+1; M=maps(c); ap=lambda f,x: INF if x==INF else f[x]
    succ={}
    for f in M:
        dom=[x for x in range(c+1) if f[x]<=c]
        # required partial map f' on f(dom) from g
        s=set()
        pats={}
        for g in M:
            pats.setdefault(tuple(ap(f,g[x]) for x in dom),set()).add(crit(g))
        for h in M:
            cs=pats.get(tuple(h[f[x]] for x in dom))
            if cs is None: continue
            if K and not any(ap(f,k)==crit(h) for k in cs): continue
            s.add(h)
        succ[f]=s
    # cycle search + longest path
    sys.setrecursionlimit(100000); col={}; best={}
    def dfs(f,st):
        col[f]=1; b=1
        for h in succ[f]:
            if col.get(h)==1: return st[st.index(h):]+[h] if h in st else [h]
            if h not in col:
                r=dfs(h,st+[h])
                if r: return r
            b=max(b,1+best[h])
        col[f]=2; best[f]=b; return None
    for f in M:
        if f not in col:
            r=dfs(f,[f])
            if r: return len(M),'CYCLE',r
    return len(M),'no cycle, longest',max(best.values())
for c in range(0,int(sys.argv[1])+1):
    for K in (True,False): print(c,'crit law' if K else 'no crit law',run(c,K),flush=True)
