# The six third rows other than the leaf row: what is base ++ [row]?
from tapes import *
rows3 = [((0,3,4),1), ((1,3,4),1), ((2,3,4),1), ((0,1,3,4),1), ((0,2,3,4),1), ((1,2,3,4),1), ((0,1,2,3,4),2)]
for r in rows3:
    P = base + [r]
    c = case(P)
    print(r, 'case', c)
    Q = P
    for step in range(12):
        c = case(Q)
        if c != 'M': break
        Q = rawStep(Q, 0)
        if Q is None: print('   M undefined'); break
        print('   M ->', Q[2:] if len(Q) <= 12 else ('%d rows' % len(Q)), 'case', case(Q))
