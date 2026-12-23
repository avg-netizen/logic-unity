import sys
from w2 import *
L=int(sys.argv[1]); fams=int(sys.argv[2])
S=set(); todo=[]
def add(P):
    for l in range(2,min(len(P),L)+1):
        q=P[:l]
        if q not in S: S.add(q); todo.append(q)
for n in range(fams): add(fam(n))
while todo:
    P=todo.pop()
    c=case(P)
    if c=='zero' or c is None: continue
    if c=='limit':
        for j in range(0,3): add(step(P,j))
        # rows grow with every copy, so three calls cover L<=8
    else: add(step(P,0))
print('number',len(S))
from collections import Counter
print(sorted(Counter(len(P) for P in S).items()))
def run(P,k,cap):
    n=0
    while True:
        c=case(P)
        if c=='zero':return (k,P)
        if n>=cap or len(P)>3000 or (c=='limit' and k>9):return None
        P=step(P,k); k+=1; n+=1
for l in range(2,L+1):
    T=sorted((P for P in S if len(P)==l),key=lambda P:kind(P))
    if len(T)>400: print(l,len(T)); continue
    print('rows',l,len(T))
    for P in T:
        st=0;Q=P
        while case(Q) in('M','del'): Q=step(Q,0);st+=1
        print('  ',kind(P),'|',case(P),st,len(Q),case(Q),kind(Q) if st else '','|',[ (lambda r:r and r[0])(run(P,k,3000)) for k in range(3)])
import re
with open('batch-r.txt','w') as f:
    for P in sorted(S,key=lambda P:(len(P),kind(P))):
        f.write(''.join('('+','.join(map(str,r))+')/%d'%l for r,l in P)+'\n')
with open('batch-r.key','w') as f:
    for P in sorted(S,key=lambda P:(len(P),kind(P))):
        Q=P;st=0
        while case(Q) in('M','del'): Q=step(Q,0);st+=1
        f.write('%d | %s | %d | %s\n'%(len(P),kind(P),st,kind(Q)))
