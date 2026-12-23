from t4 import *
for h in tapes(4):
    if stable(h): continue
    for a in (3,4):
        R=h+(((0,1,2,a,5,6),3),)
        for j in (0,1):
            x=step(R,j);n=0;cs='';mxl=0
            while case(x)!='zero' and n<20000 and len(x)<600:
                cs+={'M':'M','del':'d','successor':'s','limit':'L'}[case(x)];x=step(x,0);n+=1;mxl=max(mxl,len(x))
            print(show(R),'child',j,n,case(x),'max rows',mxl,cs[:70])
