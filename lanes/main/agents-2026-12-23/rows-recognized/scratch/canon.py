"""canon.py: on canonical tapes the forest F* is the forest of rows-cover (skel.py), without content items; the tapes of ../../rows-cover/scratch/names.txt. Also: the kid rows of the two wordings."""
import os
from star import star,rows,plain
import skel
def kid1(U): # PROOF.md: a row A that a later row N names, which is itself followed by a row that begins with the place of i
    n=len(U);return {U[i][0][3]-4 for i in range(n-1) if U[i][0][0]==0 and U[i][0][3]>3 and len(U[U[i][0][3]-4][0])==4 and U[i+1][0][0]==U[i][0][3]}
def kid2(U): # Lean: shape A, names a row N, is followed by a row N, and its place is the first entry of some later row
    n=len(U);fe=[r[0] for r,_ in U];out=set()
    for i in range(n-1):
        r=U[i][0]
        if r[0]!=0 and len(r)==4 and U[max(x for x in r[:3] if x<i+4)-4][0][0]==0 and U[i+1][0][0]==0 and i+4 in fe[i+1:]: out.add(i)
    return out
n=a=b=0
for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../rows-cover/scratch/names.txt')):
    q=eval(l.split(' ',1)[1],{'s':'s'});U=rows(0,q);n+=1
    o,_,_=star(U);k,p,lab,d=skel.forest(U)
    a+=[(i,p,plain(l)) for i,p,l,_ in o]!=list(zip(k,p,lab)) or any(l in('Lc','ANkc') for *_,l,_ in o)
    b+=kid1(U)!=kid2(U)
print('canonical tapes',n,'forest differs',a,'kid rows differ',b)
import star as S
m=c=0
for s in (2,3,6):
    for q in S.sources(s,2500,9,230): U=rows(0,q);m+=1;c+=kid1(U)!=kid2(U)
print('recognized tapes',m,'kid rows differ',c)
