from bp import *
from exp2 import rowsat
import time
def unary(p,cap,ml,tl=3):
    n=0;m=len(p);t0=time.time();k=0
    while len(p)<ml and n<cap and time.time()-t0<tl:
        c=case(p)
        if c in('zero','limit'): break
        if c=='M': p=M(p);k+=1
        else: p=p[:-1]
        n+=1;m=max(m,len(p))
    return n,k,m,case(p),len(p)
if __name__=='__main__':
    from collections import Counter
    for n in (3,4):
        C=Counter();res=[]
        for rs in itertools.product(*[list(rowsat(i)) for i in range(3,n+1)]):
            r=unary(base+rs,10**6,1200,1 if n==4 else 10); res.append((r,rs)); C[r[3]]+=1
        print(n,C); res.sort(key=lambda r:(-(r[0][3]=='zero'),-r[0][0]))
        for r in res[:14]: print(r)
