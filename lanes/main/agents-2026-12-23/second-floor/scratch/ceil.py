# ceil.py: which short tapes with wider rows reach the chain D_k = S (2j,2j+1,2j+2,2j+3)/1 (2j,...,2j+4)/2, j = 1..k ?
import itertools, sys
from rules import *
from fam import D
from over import rc
def steps(n): return [l for l in range(1,n) if n==2*l+1 or n==2*l+2 or n==2*l or (n==l+3 and l>=3)]
def wide(n,w):
    out=[]
    for m in range(3,w+1):
        for c in itertools.combinations(range(n),m-2):
            for l in ([(m-1)//2] if m<6 else sorted({m//2,(m-1)//2})): 
                if m-l>=2: out.append((c+(n,n+1),l))
    return out
if __name__=='__main__':
    ks=(2,3,4)
    A=S+[((2,3,4,5),1)]; P=D(1); G=P+[((4,5,6,7),1)]
    for nm,T,w in (('S',S,7),('A',A,7),('P',P,8),('P(4,5,6,7)',G,9)):
        n=len(T)+1; hit=[]; tot=0
        for r in wide(n,w):
            X=T+[r]
            try:
                if not stable(X): continue
            except Exception: continue
            tot+=1
            v=[]
            for k in ks:
                q=rc(X,D(k),3000)
                if q=='limit' or q=='err': v.append('?')
                elif isinstance(q,int): v.append(k)
                else: break
            if v: hit.append((r,v))
        print(nm,': stable',tot,'reach D2..:',hit[:40],flush=True)
