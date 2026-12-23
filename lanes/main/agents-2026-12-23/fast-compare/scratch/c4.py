import random
from cone import *
from w2 import mk
from c1 import txt
rng=random.Random(11);seen=set()
E0=mk('B B R N3 K4 N5')
B=[step(E0,1),step(E0,2)]
for tr in range(20000):
    P=rng.choice(B)
    if rng.random()<.8:P=P[:rng.randint(5,len(P))]
    for it in range(rng.randint(1,25)):
        if len(P)<4 or len(P)>70:break
        P=step(P,rng.choice([0,0,1]))
        if rng.random()<.35:P=P[:rng.randint(max(3,len(P)-6),len(P))]
    if 6<=len(P)<=22 and case(P)=='limit':seen.add(P)
L=sorted(seen,key=lambda P:(len(P),P))
print(len(L));rng.shuffle(L);L=sorted(L[:300],key=lambda P:(len(P),P))
with open('batch.txt','w') as f, open('batch.key','w') as k:
    for P in L:
        for Q,n in((P,-1),(step(P,0),0),(step(P,1),1)):
            f.write(txt(Q)+'\n');k.write(kind(P)+' ; %d\n'%n)
