from cond2 import *
for a,n,w in ((3,7,(0,0,0,0,0)),(4,6,(0,0,0,0,0,0))):
    R=H+(((0,1,2,a,5,6),3),);A=step(R,0);B=step(R,1);X1=step(A,0);X2=step(B,0)
    Y1=step(X1[:n],0);Y2=step(X2[:n],0)
    print(a,len(A),len(B),len(X1),len(X2),'T',show(Y1[:n]),Y1[:n]==Y2[:n],case(Y1[:n]),len(Y1),len(Y2))
    p=X1[:n+1]
    for k in range(7):
        print('   ',k,case(p),show(p[:2]+p[n-1:]),p[:n]==X1[:n] and case(p[:n+1]));p=step(p,0)
