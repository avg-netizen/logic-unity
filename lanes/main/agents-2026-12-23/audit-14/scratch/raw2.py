# second list of raw14: which tape with least row number has 1, 1, 2, 4, 10, 23, 56, 134 names below it?
import sys; sys.path.insert(0,'../../row-count/scratch'); sys.dont_write_bytecode=True
from walk import *
W=walk(10); early={P[:-1] for P in W if len(P)>2}; order=[P for P in W if P in early]
want=[1,1,2,4,10,23,56,134]; c=[0]*8
for P in reversed(order):
    if c==want: print('found below',P[2:]); break
    if len(P)<=9: c[len(P)-2]+=1
