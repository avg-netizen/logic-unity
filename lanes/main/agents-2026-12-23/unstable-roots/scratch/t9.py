from ord import *
import random,time,collections
n=int(sys.argv[1]);T=float(sys.argv[2]);rng=random.Random(int(sys.argv[3]));t0=time.time();c=collections.Counter()
R={i:rows(i) for i in range(3,n+1)}
LIM[0]=120
def val(x,b=3000):
    try:return rk(x,b)
    except(Hard,RecursionError):return None
while time.time()-t0<T:
    h=base
    for i in range(3,n+1):
        z=rng.random()
        h+=(((0,1,2,i,i+1),2) if z<.3 else ((0,1,2,rng.randint(3,i-1),i,i+1),3) if z<.45 and i>3 else rng.choice(R[i]),)
    if stable(h):continue
    q=comp(h);a=val(h)
    if a is None: c['hard P']+=1;continue
    b=val(q)
    k=('fin' if all(e==() for e in a) else 'inf')+(' zero' if a==() else '')+(' ?' if b is None else ' =' if a==b else ' <' if a<b else ' GREATER')+(' last bad' if suitable(h[-1][0]) and len(fullcomp(h,n))>n else ' last ok')
    c[k]+=1
    if 'GREATER' in k and c[k]<=4 or ('last ok' in k and '=' not in k and '?' not in k and c[k]<=4) or (c[k]<=2 and '<' in k): print(k,show(h),so(a),'|',show(q),so(b),flush=True)
    if len(mem)>400000: mem.clear();step.cache_clear()
print(n,sorted(c.items()))
