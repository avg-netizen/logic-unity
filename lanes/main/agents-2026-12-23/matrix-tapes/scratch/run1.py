import sys,random; sys.path.insert(0,'.')
from rep import *
random.seed(3)
for L,ns,sec in((4,(2,),40),(5,(1,),12)):
    st=[A for A in standard(2,L) if len(A)==L and max(c[1] for c in A)<=1] if L==5 else [A for A in standard(2,L) if max(c[1] for c in A)<=1]
    ok=0;bad=[]
    for A in st:
        t=build(A)
        if t is None: bad.append((A,'no tape')); continue
        for n in ns:
            C=expand(A,n)
            if not C or C==A[:-1]: 
                ok+=1; continue
            r=search(t,C,sec,110,400)
            if r: ok+=1
            else: bad.append((A,n)); print('not found',ms(A),n,flush=True)
    print('L',L,'n',ns,'matrices with second row <= 1:',len(st),'found',ok,'not',len(bad),flush=True)
