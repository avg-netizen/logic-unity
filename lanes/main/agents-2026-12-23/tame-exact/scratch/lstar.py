from bfsmeet import *
import collections
L=base+(((0,1,2,3,4),2),((3,4,5),1),((1,2,4,5,6),2),((0,1,2,4,6,7),3))
def lin(p,nmax,ml):
    out=[];c=collections.Counter()
    for i in range(nmax):
        k=case(p);c[k]+=1
        if k=='successor': out.append((i,p))
        if k=='zero' or k=='limit' or len(p)>ml: break
        p=step(p,0);step.cache_clear()
    return i,k,len(p),dict(c),out,p
for m in (0,1):
    i,k,n,c,s,p=lin(step(L,m),400000,3000)
    print('child',m,'steps',i,k,n,c,'successors',[(a,len(q)) for a,q in s][:10],len(s))
    for a,q in s[-6:]: print('    ',a,show(q)[:200])
    if k=='limit': print('   limit',show(p)[:400])
    if m==0: S0=set(q for a,q in s)
    else: print('common successors',[len(q) for a,q in s if q in S0])
