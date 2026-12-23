# unstable limit tapes with n rows: ranks of the first children, and whether the first stable tape below child m is met below child m+1
from rk import *
import sys,random,collections,time
def lim_rows(i):
    return [((0,1,2,a,i,i+1),3) for a in range(3,i)]
if __name__=='__main__':
    n=int(sys.argv[1]);t0=time.time();lim=float(sys.argv[2]);samp=len(sys.argv)>3
    c=collections.Counter();ex={}
    def gen():
        if not samp:
            for h in tapes(n-1): yield h
        else:
            rng=random.Random(int(sys.argv[3]))
            while True: yield base+tuple(rng.choice(rows(i)) for i in range(3,n))
    for h in gen():
        if time.time()-t0>lim: print('time');break
        if stable(h): continue
        for r in lim_rows(n):
            L=h+(r,)
            if case(L)!='limit': continue
            c['limit']+=1
            clear()
            v=[rk(step(L,m)) for m in range(4)]
            if None in v: c['hard']+=1;continue
            k='const' if len(set(v))==1 else ('mono' if all(v[i]<=v[i+1] for i in range(3)) else 'NOT')
            if k=='const': k+='0' if not any(v[0]) else '+'
            c[k]+=1
            ex.setdefault(k,[]).append((show(L),[sr(x) for x in v]))
    print(n,dict(c))
    for k in ex:
        for e in ex[k][:6]+ex[k][-3:]: print('  ',k,e)
