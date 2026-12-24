"""valtest.py: the value of F* is the value of the library, and the leaves are the events, each once: random words."""
import random
from star import *
import skel; star_T=skel.T
r=random.Random(9);one=('m','s','s',(),());KK=['s',one,('r',one),('m','s','s',('s',),(0,)),('r',('m','s','s',('s',),(0,1))),('m',one,'s',(),())];n=bad=dup=0
for _ in range(60000):
    d=r.randint(1,3);m=r.randint(1,11);w=tuple(r.randrange(d+k) if r.random()<.5 or k==0 else r.randrange(max(d,d+k-4),d+k) for k in range(m));K=[r.choice(KK) for _ in range(d)]
    E=[comp(x,0) for x in K];v=value(d,E,w);u=comp(('m','s','s',tuple(K),w),0)[3];n+=1
    L=[]
    def go(t): L.append(t[0]);[go(y) for f,y in t[1]]
    for t in trees(read(d,w)): go(t)
    if sorted(L)!=list(range(m)): dup+=1
    if star_T['scmp'](v,u)!=0: bad+=1;print(w,K,v,u) if bad<4 else 0
print('words',n,'value differs',bad,'an event not exactly once',dup)
