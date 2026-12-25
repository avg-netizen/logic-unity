import sys; sys.path.insert(0,'.')
from tp import *
def run(p,n=14,m=1):
    for _ in range(n):
        print(B.case(p)[0],sh(p)[:330]); p=call(p,m)
        if p is None or len(p[0])>60: print('..'); break
print('C8 E0');run(B.E(C8,0))
print('root over entry');run(T((0,1,2,3,4,5),(3,4,5,6),(3,4,5,6,7)))
print('node over entry');run(T((0,1,2,3,4,5),(3,4,5,6),(3,4,5,6,7),(3,4,5,6,7,8)))
print('l1');run(T((0,1,2,3,4,5),(3,4,5,6),(3,4,5,6,7),(0,1,2,5,7,8)))
