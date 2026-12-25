import sys; sys.path.insert(0,'.')
from tp import *
import collections
s=cone(C8,9,2,300000)
s=[q for q in s if len(q[0])<=9]
print(len(s)); bad=[0]
def c(p,q):
    v=cmp(p,q)
    if v is None: bad[0]+=1; return 0
    return v
l=sorted(s,key=functools.cmp_to_key(c)); print('bad',bad)
print(collections.Counter(len(q[0]) for q in l))
for q in l:
    if len(q[0])<=7 : print(B.case(q)[0],sh(q))
for L,N in((1,2),(2,2),(3,2),(4,2),(5,2)): print(L,len(standard(N,L)))
