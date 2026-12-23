from t4 import *
R=base+(((0,1,2,3,4),2),((3,4,5),1),((0,2,4,5,6),2),((0,1,2,3,6,7),3))
for j in range(4):
    x=step(R,j);n=0
    print('E',j+1,show(x),so(rk(x,9999)))
    while case(x)!='zero' and j<2:
        x=step(x,0);n+=1;print('   ',n,case(x),show(x),so(rk(x,9999)))
print(so(rk(R,9999)))
