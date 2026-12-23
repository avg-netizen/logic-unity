# limit tapes over H with rank H > rank comp H: are the ranks of the children monotone
from rk import *
import sys,random,collections,time
lowP=base+(((1,3,4),1),((1,3,4,5),1),((0,2,3,4,5,6),2),((0,1,2,6,7),2),((0,1,2,5,6,7,8),3))
risP=base+(((0,3,4),1),((1,3,4,5),1),((0,1,2,5,6),2),((0,2,4,6,7),2))
def kids(H,a,k=4,b=4000,ml=250):
    n=len(H)+1;L=H+(((0,1,2,a,n,n+1),3),)
    return case(L),[rk(step(L,m),b,ml) for m in range(k)]
if __name__=='__main__':
    for H in (lowP,risP):
        print(show(H),rk(H),rk(comp(H)))
        for a in range(3,len(H)+1): 
            c,v=kids(H,a);print('  a',a,c,[sr(x) if x else None for x in v],flush=True)
    rng=random.Random(int(sys.argv[1]));t0=time.time();c=collections.Counter()
    while time.time()-t0<float(sys.argv[2]):
        N=rng.choice((5,6,7,8));H=base+tuple(rng.choice(rows(i)) for i in range(3,N+1));clear()
        if stable(H): continue
        r=rk(H);s=rk(comp(H))
        if r is None or s is None: c['?']+=1;continue
        c['low' if s<r else 'high' if s>r else 'eq']+=1
        if s!=r:
            for a in range(3,N+1):
                k,v=kids(H,a,3,2500,150)
                if k!='limit' : continue
                if None in v: 
                    c['kids?']+=1
                    if v[0] and v[1] and v[0]>v[1]: print('NOTMONO',show(H),a,v)
                    continue
                m=v==sorted(v);c['mono' if m else 'NOTMONO']+=1
                if not m: print('NOTMONO',show(H),a,[sr(x) for x in v],flush=True)
    print(dict(c))
