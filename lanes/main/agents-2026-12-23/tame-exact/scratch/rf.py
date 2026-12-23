from law import *
for a in (3,4):
    L=base+(((0,1,2,3,4),2),((0,1,3,4,5),2),((0,1,2,a,5,6),3))
    for m in range(3):
        A=step(L,m);z=norm(A,3000,400)
        print(a,m,len(A),'first limit/base',len(z[0]) if z else None,'succ before',z and z[1],z and show(z[0])[-90:])
    p=step(L,0)
    for _ in range(12):
        print('   ',case(p),len(p),show(p)[-80:]); p=step(p,0)
        if p is None: break
    for m in (0,1): print('hit',a,m,hits(step(L,m),step(L,m+1),6000,60),'rev',hits(step(L,m+1),step(L,m),6000,60))
