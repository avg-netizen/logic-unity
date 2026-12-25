# addtest.py: "2-open" rows: no copy may begin at an address below 3. Test: the run of U + X (rows of X after the base, entries >= 3 moved) is U + (run of X), call by call.
import random
from rules import *
from fam import add, D
from over import rows
def low(P):  # does the last row, by rule 5, copy from an address 1 or 2 ?
    t,l=P[-1]; return t[-(l+2)] in (1,2)
if __name__=='__main__':
    random.seed(3); c=dict(calls=0,bad=0,low_stop=0,runs=0,limits=0); badl=[]
    def rnd(n,B=S[:2]):
        P=list(B)
        while len(P)<n:
            r=random.choice(rows(len(P)+1)); 
            if stable(P+[r]): P.append(r)
        return P
    for _ in range(3000):
        U=rnd(random.randint(2,7)); X=rnd(random.randint(3,7)) if random.random()<.8 else D(random.randint(1,3))
        c['runs']+=1
        for s in range(25):
            if len(X)<=2 or len(X)>150: break
            if rule(X)==5 and low(X): c['low_stop']+=1; break
            r1=rule(X); T=add(U,X)
            if rule(T)!=r1: c['bad']+=1; badl.append((show(U),show(X),'rule')); break
            Y=call(X); Z=call(T); c['calls']+=1; c['limits']+=r1==4
            if Z!=add(U,Y): c['bad']+=1; badl.append((show(U),show(X),'call')); break
            X=Y
    print(c); print(badl[:5])
