from un import *
S=lambda t:base+t
H=S((((0,1,2,3,4),2),((0,1,3,4,5),2)))
for a in (3,4):
    R=H+(((0,1,2,a,5,6),3),)
    E1=step(R,0);E2=step(R,1);X1=step(E1,0);X2=step(E2,0)
    C=comp(H)
    print(a,len(E1),len(E2),len(X1),len(X2),case(E1),case(E2),'C',show(C),X1[:len(C)]==C,X2[:len(C)]==C)
    Y=X1[:6]
    print(' Y',show(Y),case(Y),X2[:6]==Y)
x=C
for i in range(6): print(len(x),case(x),show(x));x=step(x,0)
import collections
c=collections.Counter()
for n in (3,4,5):
    for p in tapes(n):
        pass
