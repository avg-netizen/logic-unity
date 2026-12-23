from ord import *
import random,time,collections
n=int(sys.argv[1]);T=float(sys.argv[2]);rng=random.Random(int(sys.argv[3]));t0=time.time();c=collections.Counter()
LIM[0]=150
def val(x,b=4000):
    try:return rk(x,b)
    except(Hard,RecursionError):return None
R={i:rows(i) for i in range(3,n+1)}
pool=None
if n==6:
    pool=[h+(((0,1,2,a,n,n+1),3),) for h in tapes(n-1) if not stable(h) for a in range(3,n)]
best=0
while time.time()-t0<T:
    if pool is not None:
        if not pool:break
        L=pool.pop()
    else:
        h=base
        for i in range(3,n):
            z=rng.random()
            h+=(((0,1,2,i,i+1),2) if z<.25 else rng.choice(R[i]),)
        if stable(h):continue
        L=h+(((0,1,2,rng.randint(3,n-1),n,n+1),3),)
    v=[val(step(L,j)) for j in range(3)]
    v=[x for x in v if x is not None]
    c['roots']+=1
    if len(v)<2:continue
    c['two children known']+=1
    if any(x>y for x,y in zip(v,v[1:])):
        c['falls']+=1
        if c['falls']<=5: print('FALLS',show(L),[so(x) for x in v],flush=True)
    if len(mem)>300000: mem.clear();step.cache_clear()
print(n,dict(c))
