import sys,time; sys.path.insert(0,'.')
from small import *
MAX=int(sys.argv[1])
P={}; A={0:[Z]}
for n in range(1,MAX+1):
    P[n]=[((i,x),) for x in A[n-1] for i in range(0,4) if (not x or x[0][0]<=i+1)]
    A[n]=[]
    for k in range(1,n+1):
        for p in P[k]:
            for x in A[n-k]:
                if not x or cmpp(p[0],x[0])>=0: A[n].append(p+x)
C=[p for n in P for p in P[n] if p[0][0]==0 and iseps(p)]
pool=[x for n in range(0,5) for x in A[n] if x and x[0][0]==1]
def over(c,bound):
    out={}
    L=level(ONE,c)[0]
    for x in pool:
        if lt(split(0,x)[0],L):
            b=thr(c,x)
            if le(b,bound): out[b]=1
    return list(out)[:25]
low=nest=tested=0; found=[]; nonlam=0
for k_,c in enumerate(C):
    if k_%200==0: print('c',k_,len(C),'low',low,'nest',nest,'non-laminar',nonlam,'tested',tested,'found',len(found),flush=True)
    m=mu(c)
    if lt(c,BHO):
        low+=1; assert lt(m,th(S(Om(1),c))); continue   # mu_c < next epsilon number
    for y in over(c,m):
        nest+=1
        if not lt(m,mu(y)): continue
        nonlam+=1
        for u in over(y,m):
            w=exp(mulp(u,W))
            if lt(m,w):
                tested+=1
                if mts(c,w)!=lexcov(c,w): found.append((c,y,u,w))
print('END c below BHO',low,'pairs c<y<=mu_c',nest,'with mu_y>mu_c',nonlam,'four points',tested,'mts not lex maximal',len(found))
found.sort(key=lambda t:len(str(t[0]))+len(str(t[1])))
for f in found[:3]: print('  c=',sh(f[0]),'\n  y=',sh(f[1])[:200],'\n  u=',sh(f[2])[:300],' o collision',o((f[0],f[2],f[3]),mts)==o((f[1],f[2],f[3]),mts))
