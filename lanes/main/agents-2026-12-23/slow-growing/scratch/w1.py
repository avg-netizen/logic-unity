import random
from cone import *
rng=random.Random(1)
best={}
import collections
delc=0
for trial in range(3000):
    P=fam(rng.choice([0,0,1,2]))
    st=None
    for it in range(400):
        c=case(P)
        if c=='zero':break
        if c in('M','del'):
            if c=='del':delc+=1
            if st is None: st=(len(P),P,0)
            st=(st[0],st[1],st[2]+1)
        else:
            if st:
                L=st[0]
                if st[2]>best.get(L,(0,))[0]: best[L]=(st[2],st[1])
            st=None
        if len(P)>400:
            P=P[:rng.randint(3,60)]; st=None; continue
        if rng.random()<.25 and len(P)>4: P=P[:rng.randint(3,len(P))]; st=None  # prefixes are in the cone
        else: P=step(P,rng.choice([0,0,0,1]))
print('del',delc)
for L in sorted(best)[:40]: print(L,best[L][0],kind(best[L][1]))
