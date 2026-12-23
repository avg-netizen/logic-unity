# w^2+2 against w*c+1: the better first move, c = 1..25 (branch and bound of least-play, two limits for the exposures)
import sys; sys.path.insert(0,'../../least-play/scratch'); sys.dont_write_bytecode=True
from fail import *
for c in range(1,26):
    s=((1,0,num(2)),(0,c,num(1)))
    try: a=least2(s,ZERO,first=0)[0]; b=least2(s,ZERO,first=1)[0]
    except AssertionError: print(c,'open'); continue
    print(c,'w^2+2' if a<b else 'other' if b<a else 'equal',end='; ',flush=True)
