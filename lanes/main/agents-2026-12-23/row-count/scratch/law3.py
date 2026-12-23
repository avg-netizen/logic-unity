from walk import *
from law2 import par,ptk
import collections,random
def exc(P):
    g=par(P);out=[]
    m={}
    for n in range(4,len(P)+1):
        k=g[n]
        if k[0] in 'NS':
            a=k[-1]
            for i in range(a+1,n):
                if ptk(g,i)<a: out.append((n,k,i,g[i])); break
    return out
if __name__=='__main__':
    random.seed(1); seen=0; tot=0
    for L in (14,18,24,32):
      for t in range(60):
        P=fam(3)[:L]
        for s in range(400):
            c=case(P)
            if c=='zero':break
            r=random.random()
            if c=='limit':
                j=random.choice((0,0,1,2)); Q=step(P,j)
                P=Q[:random.randint(max(4,min(len(Q),L)*2//3),min(len(Q),L))] if r<.5 else Q[:L]
            else: P=step(P,0)[:L]
            if r>.93 and len(P)>6: P=P[:random.randint(5,len(P))]
            tot+=1
            e=exc(P)
            if e:
                seen+=1
                if seen<6: print(L,kind(P),e[:3])
    print(tot,seen)
