import sys; sys.argv=['x','9','8','6']
from clo import *
x=(0,2,3,5,6,7);dx=diagram(x);print(sorted(dx)); print(dx==diagram((1,2,3,4,6,7)))
from collections import Counter
ks=[((0,1,2),1),((0,1,3),1),((0,2,3),1),((1,3,4),1),((2,3,4),1),((2,3,5),1),((3,4,5),1),((1,3,5),1),((0,3,5),1)]
for z in itertools.combinations(range(1,8),5):
    z=(0,)+z
    if all(a<=b for a,b in zip(z,(0,2,3,4,6,7))):
        d=diagram(z)^dx
        print(z,sorted(d)[:6],'caught',any(k in d for k in ks))
