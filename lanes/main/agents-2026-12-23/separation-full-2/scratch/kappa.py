import re,random,sys
src=open('/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/separation-full/scratch/jmap.py').read()
exec(src[:src.index('# the map')])
N0=None; G0=(0,None,None,()); Om=(0,None,None,((G0,()),)); ell=(0,None,Om,()); kap=(2,None,G0,())
r=random.Random(3)
from functools import cmp_to_key
def rnd(d,l):
    if d==0 or r.random()<.15: return None
    n=r.choice([0,0,1,2]); s=sorted([(rnd(d-1,l),()) for _ in range(r.choice([0,1,1,2,3]))],key=cmp_to_key(ct),reverse=True)
    p=rnd(d-1,l) if n==0 else None
    q=rnd(d-1,l) if n<2 else (r.choice([None,G0,Om,ell]) if l else None)
    return (n,p,q,tuple(s))
P={rnd(r.randint(0,6),False) for _ in range(20000)}
print('M',len(P),'not below kappa',sum(cE(u,kap)>=0 for u in P),'kappa/ell',cE(G0,ell),'stage 2:',sum(1 for u in P if u and u[0]==2))
Q=[u for u in {rnd(r.randint(0,5),True) for _ in range(20000)} if cE(u,kap)<0]; b=0
for _ in range(40000):
    p,q=r.choice(Q),r.choice(Q); s=tuple(sorted([(r.choice(Q),()) for _ in range(r.randint(0,3))],key=cmp_to_key(ct),reverse=True)); b+=cE((0,p,q,s),kap)>=0
print('stage 0 over parts below kappa, not below kappa:',b)
