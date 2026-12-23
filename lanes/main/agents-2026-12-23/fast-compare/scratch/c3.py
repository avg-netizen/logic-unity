import random
from cone import *
from w2 import mk
from c1 import txt
rng=random.Random(7);seen=set()
E0=mk('B B R N3 K4 N5')
for tr in range(30000):
    P=E0
    for it in range(rng.randint(1,25)):
        if len(P)<4 or len(P)>60:break
        P=step(P,rng.choice([0,0,1]))
        if rng.random()<.3:P=P[:rng.randint(max(3,len(P)-4),len(P))]
    if 4<=len(P)<=14 and case(P)=='limit':
        # last part only: skip sums (a row R after row 3)
        if any(r[:3]==(0,1,2) and len(r)==5 for r,l in P[3:]):continue
        seen.add(P)
L=sorted(seen,key=lambda P:(len(P),P))
print(len(L));rng.shuffle(L);L=sorted(L[:170],key=lambda P:(len(P),P))
with open('batch.txt','w') as f, open('batch.key','w') as k:
    for P in L:
        for Q,n in((P,-1),(step(P,0),0),(step(P,1),1)):
            f.write(txt(Q)+'\n');k.write(kind(P)+' ; %d\n'%n)
