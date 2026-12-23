from un import *
import time
for a in (3,4):
  for j in (0,1):
    R=base+(((0,1,2,3,4),2),((0,1,3,4,5),2),((0,1,2,a,5,6),3))
    x=step(R,j);n=0;L=[];t0=time.time();lo=10**9;K=''
    while case(x) not in('zero','successor') and time.time()-t0<30 and len(x)<20000:
        L.append(len(x)); 
        if n<16: print('  ',case(x),len(x),show(x)[:260])
        K+={'M':'M','limit':'L','del':'d'}[case(x)]
        q=x;x=step(x,0);step.cache_clear();n+=1
    print('a',a,'child',j,n,case(x),len(x),'lengths',L[::max(1,len(L)//40)],K[:100],flush=True)
