# from child m by M and del calls only: is a tape reached that lies in the cone of child m+1 (linear cones only)
from join import *
import signal
def go(n,T,seed,all6=False):
    rng=random.Random(seed);t0=time.time();c=collections.Counter();ex={};seen=set()
    def gen():
        if all6:
            for h in tapes(n-1):
                if not stable(h):
                    for a in range(3,n): yield h,a
        else:
            while True:
                h=base+tuple(rng.choice(rows(i)) for i in range(3,n))
                if not stable(h): yield h,rng.randint(3,n-1)
    for h,a in gen():
        if time.time()-t0>T: c['time']+=1;break
        L=h+(((0,1,2,a,n,n+1),3),)
        if L in seen: continue
        seen.add(L);clear();c['L']+=1
        C=[chain_of(step(L,m),1500,80) for m in range(3)]
        if None in C: c['hard']+=1;continue
        r=[vals(x)[1] for x in C]
        for m in (0,1):
            s1=set(C[m+1]);j=next(i for i,p in enumerate(C[m]) if p in s1)
            ks=[case(p) for p in C[m][:j]]
            ch=(m>0 or j>0)
            k=('zero ' if not any(r) else 'pos ')+('forced' if 'successor' not in ks else 'SUCC')+(' at0' if j==0 else '')+('' if r==sorted(r) else ' NOTMONO')+(' at zero tape' if case(C[m][j])=='zero' else '')
            c[k]+=1
            if j: ex.setdefault(k,[]).append((show(L),'child',m,'ranks',r,'meet after',j,ks[:12]))
    print(n,seed,dict(c))
    for k in sorted(ex):
        if 'zero ' in k and 'SUCC' not in k: continue
        for e in sorted(ex[k],key=lambda e:len(e[0]))[:3]: print('  ',k,*e)
if __name__=='__main__': go(int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]),len(sys.argv)>4)
