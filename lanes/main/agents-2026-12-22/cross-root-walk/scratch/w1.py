# all-zero walk from family epsStep 0: print tape lengths and case at each step (first 80 steps)
import sys
from tapes import *
T = epsStep
root = family(T,0)
print('root rows', len(root)); show(root)
P = root
for step in range(1, 60):
    c = case(P)
    P = rawStep(P,0)
    print(step, c, '->', len(P), 'last row', P[-1], case(P))
