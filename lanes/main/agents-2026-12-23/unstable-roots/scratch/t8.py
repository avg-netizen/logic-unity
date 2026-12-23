from t4 import *
import random,time
def names2(R,rng,tries,mx,maxlen):
    out={}
    for t in range(tries):
        p=R;a=();big=rng.choice((0,0,1,2,2))
        z=rng.random()
        while len(a)<mx and len(p)<=maxlen:
            c=case(p)
            if c=='zero':break
            if c=='successor': out[a]=p
            j=(rng.choice((0,1,2)) if (len(a)==0 or rng.random()<z*.5) else 0) if c=='limit' else 0
            p=step(p,j)
            if p is None:break
            a+=(j,)
    return out
def analyse(R,rng,tries=12,mx=80,maxlen=60,cap=60):
    d=names2(R,rng,tries,mx,maxlen);it=list(d.items())
    if len(it)>cap: it=rng.sample(it,cap)
    nm=[]
    for a,p in it:
        try:nm.append((a,p,rk(p[:-1],1500)))
        except(Hard,RecursionError):pass
    eq=rev=None;ce=cr=0
    for x in nm:
        for y in nm:
            s=un.scan(len(x[0])+len(y[0]),R,R,x[0],y[0])
            if s!=(x[2]<y[2]):
                w=(len(x[0])+len(y[0]),x,y,s)
                if x[2]==y[2]: ce+=1;eq=w if eq is None or w[0]<eq[0] else eq
                else: cr+=1;rev=w if rev is None or w[0]<rev[0] else rev
    return len(nm),ce,eq,cr,rev
def pr(w):
    _,x,y,s=w;return '%s [%s] %s || %s [%s] %s || scan %s'%(x[0],show(x[1]),so(x[2]),y[0],show(y[1]),so(y[2]),s)
if __name__=='__main__':
    n=int(sys.argv[1]);T=float(sys.argv[2]);rng=random.Random(int(sys.argv[3]));t0=time.time();tot=wi=ne=nr=0;best=None
    pool=None
    if n<=6:
        pool=[h+(((0,1,2,a,n,n+1),3),) for h in tapes(n-1) if not stable(h) for a in range(3,n)];rng.shuffle(pool)
    R5=[r for r in (tapes(5))]
    while time.time()-t0<T:
        if pool is not None:
            if not pool:break
            R=pool.pop()
        else:
            h=rng.choice(R5)
            while len(h)<n-1: h+=(rng.choice(rows(len(h)+1)) if rng.random()<.5 else rng.choice([((0,1,2,len(h)+1,len(h)+2),2)]+[((0,1,2,a,len(h)+1,len(h)+2),3) for a in range(3,len(h)+1)]),)
            if stable(h): continue
            R=h+(((0,1,2,rng.randint(3,n-1),n,n+1),3),)
        try: r=analyse(R,rng)
        except(Hard,RecursionError):continue
        tot+=1
        if r[0]>1:wi+=1
        if r[1]:ne+=1
        if r[3]:nr+=1
        if r[3] and (best is None or r[4][0]<best[0]): best=(r[4][0],);print('REVERSED',show(R),pr(r[4]),flush=True)
        if r[1] and ne<=4: print('equal   ',show(R),pr(r[2]),flush=True)
        if len(mem)>300000: mem.clear();step.cache_clear()
    print(n,'roots',tot,'with two names',wi,'wrong at equal ranks',ne,'reversed',nr)
