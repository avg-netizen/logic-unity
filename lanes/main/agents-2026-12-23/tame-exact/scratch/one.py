from bfsmeet import *
def K(*t): return base+t
Ls=[K(((0,1,2,3,4),2),((3,4,5),1),((1,2,4,5,6),2),((0,1,2,4,6,7),3)),K(((2,3,4),1),((0,1,2,4,5),2),((0,1,3,5,6),2),((0,1,2,4,6,7),3)),K(((0,2,3,4),1),((0,1,3,4,5),2),((0,1,2,5,6),2),((0,1,2,4,6,7),3))]
for L in Ls:
    print('==',show(L),[ (lambda r: sr(r) if r else None)(rk(step(L,m),6000,200)) for m in range(3)])
    F=forced(step(L,0),40)
    for p in F[:3]+F[-3:]: print('   0:',case(p),len(p),show(p)[:330])
    F=forced(step(L,1),40)
    for p in F[:3]+F[-2:]: print('   1:',case(p),len(p),show(p)[:330])
