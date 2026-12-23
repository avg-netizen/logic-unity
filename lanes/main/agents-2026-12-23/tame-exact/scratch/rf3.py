from law import *
L=base+(((0,1,2,3,4),2),((0,1,3,4,5),2),((0,1,2,4,5,6),3))
for m in (0,1):
    A=step(L,m);Y=step(A,0);D=Y[:5]
    print(case(A),show(D))
    for r in (((0,1,2,6,7),2),((3,6,7),1),((0,1,2,3,6,7),3)):
        U=D+(r,);print('  ',r,case(U),[show(step(U,i)[:7]) if step(U,i) else None for i in range(3)])
