# G_P(n) by the program, rows of calls; random tapes of the chain cones. Also stretch bounds.
import random,sys
from cone import *
sys.setrecursionlimit(10000)
def G(P,n,cap=200000):
    c=0
    for it in range(cap):
        k=case(P)
        if k=='zero':return c
        if k=='successor':c+=1
        P=step(P,n)
        if len(P)>3000:return None
    return None
rng=random.Random(5);seen={};eq=0;tested=0;ratio=0;rr=0
for tr in range(4000):
    P=fam(0)[:rng.randint(3,12)]
    for it in range(rng.randint(0,12)):
        if len(P)<4 or len(P)>40:break
        P=step(P,0)
        if rng.random()<.4:P=P[:rng.randint(3,len(P))]
    if P in seen or len(P)>14 or len(P)<3:continue
    # stretch
    Q=P;s=0
    while case(Q) in('M','del'):Q=step(Q,0);s+=1
    ratio=max(ratio,s/len(P));rr=max(rr,len(Q)/len(P)**2)
    assert 2*s<=3*len(P) and len(Q)<=len(P)+len(P)**2
    g=G(P,0,20000);seen[P]=g
    if g is None:continue
    tested+=1
    assert len(P)<=g+2,(kind(P),g)
    if case(P)=='limit':
        c=len(step(P,0));assert c<=g+2
        if c==g+2:eq+=1
        if len(P)<=6:print(kind(P),'| G(0)',g,'rows of call 0',c)
print('tapes',len(seen),'with G(0) computed',tested,'limit tapes with equality',eq,'max stretch/L',ratio,'max rows/L^2',rr)
