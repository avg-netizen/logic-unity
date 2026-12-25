import sys; sys.path.insert(0,'.')
from tp import *
n3=(0,1,2,3,4,5);e1=(3,4,5,6);R1=(3,4,5,6,7);e2=(5,6,7,8);R2=(5,6,7,8,9)
def run(p,n=8,m=1):
    for _ in range(n):
        print(B.case(p)[0],len(p[0]),sh(p)[:420]); p=call(p,m)
        if p is None or len(p[0])>90: print('..',len(p[0])); break
print('X= e R e2 R2');run(T(n3,e1,R1,e2,R2),12,0)
print('X m=1');run(T(n3,e1,R1,e2,R2),9,1)
print('e R e2 R1');run(T(n3,e1,R1,e2,(3,4,5,8,9)),6)
print('e R R1');run(T(n3,e1,R1,(3,4,5,7,8)),8)
