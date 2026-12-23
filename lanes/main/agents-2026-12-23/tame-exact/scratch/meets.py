# the first stable tape X below child m: does it reach by M and del a tape of the (linear) cone of child m+1
from join import *
import signal
class TO(Exception):pass
def h_(*a): raise TO
signal.signal(signal.SIGALRM,h_)
def kgen(n,rng):
    # rows biased to those that make successors and unstable rows
    h=base
    for i in range(3,n):
        z=rng.random()
        if z<.25: r=((0,1,2,i,i+1),2)
        elif z<.35: r=((i-1,i,i+1),1) if i>3 else ((0,i,i+1),1)
        else: r=rng.choice(rows(i))
        h+=(r,)
    return h
def go(n,T,seed):
    rng=random.Random(seed);t0=time.time();c=collections.Counter();ex={};seen=set()
    while time.time()-t0<T:
        h=kgen(n,rng)
        if stable(h): continue
        a=rng.randint(3,n-1);L=h+(((0,1,2,a,n,n+1),3),)
        if L in seen: continue
        seen.add(L);clear();c['L']+=1
        signal.alarm(4)
        try:
            C0=chain_of(step(L,0),800,60)
            if C0 is None: c['hard0']+=1;signal.alarm(0);continue
            if vals(C0)[1]==0: c['zero']+=1;signal.alarm(0);continue
            C1=chain_of(step(L,1),20000,150)
            signal.alarm(0)
        except TO: c['slow']+=1;continue
        if C1 is None: c['hard1']+=1;continue
        r0,r1=vals(C0)[1],vals(C1)[1]
        s1=set(C1);st=next(i for i,p in enumerate(C0) if stable(p) and not C0[0][:len(p)]==p)if any(stable(p) and C0[0][:len(p)]!=p for p in C0) else 0
        pre='child ' if C0[0] in s1 else ''
        j=next(i for i in range(st,len(C0)) if C0[i] in s1)
        ks=[case(p) for p in C0[st:j]]
        k=pre+('X forced' if 'successor' not in ks else 'X SUCC')+(' FALL' if r1<r0 else '')
        c[k]+=1
        if 'SUCC' in k or 'FALL' in k: ex.setdefault(k,[]).append((len(L),show(L),r0,r1,'X len',len(C0[st]),'steps',j-st,'succ',ks.count('successor'),'at',len(C0[j])))
    print(n,seed,dict(c))
    for k in ex:
        for e in sorted(ex[k],key=lambda e:len(e[1]))[:6]: print('  ',k,*e)
if __name__=='__main__': go(int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]))
