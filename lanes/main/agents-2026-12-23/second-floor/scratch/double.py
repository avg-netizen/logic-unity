# double.py: does U (0,1,2,n,n+1)/2 (2,n,n+1,n+2)/1 pass U + body(U) (U, and above it the linked copy of U) ?
import random
from rules import *
from over import rows, rc
from fam import add, D
def body(P): return [((0,1,2,3,4),2)]+[(((0,1,2)+tuple(x+3 for x in r),3) if len(r)==3 else (tuple(x+3 for x in r),l)) for r,l in P]
def att(U,B): d=len(U)-2; return U+[(tuple(x if x<=2 else x+d for x in r),l) for r,l in B]
if __name__=='__main__':
    random.seed(5); ok=bad=0; steps={}
    for _ in range(400):
        U=S[:2]
        for _ in range(random.randint(0,6)):
            for _ in range(20):
                r=random.choice(rows(len(U)+1))
                if stable(U+[r]): U=U+[r]; break
        n=len(U)+1; X=U+[((0,1,2,n,n+1),2),((2,n,n+1,n+2),1)]; T=att(U,body(U))
        m=0
        for m in range(6):
            if X[:len(T)]==T or rule(X) in (1,4): break
            X=call(X)
        good=X[:len(T)]==T; ok+=good; bad+=not good; steps[(m,len(X)-len(T))]=steps.get((m,len(X)-len(T)),0)+1
        if not good and bad<4: print(show(U),'|',show(X))
    print(ok,bad,steps)
