from bp import *
rng=random.Random(1); best={}
import time; t0=time.time()
rat={}
while time.time()-t0<40:
    n=rng.randint(3,14); p=rand(n,rng,rng.random())
    L=mchain(p)
    if len(L)-1>best.get(n,(0,))[0]: best[n]=(len(L)-1,L[:20],p)
    if len(L)>1 and max(L)/n>rat.get(n,(0,))[0]: rat[n]=(max(L)/n,L[:12])
for n in sorted(best): print(n,best[n][0],best[n][1], rat.get(n))
