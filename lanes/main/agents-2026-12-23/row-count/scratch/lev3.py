from lev2 import *
for M in (3,4,5):
    g=[(a,b) for a in range(0,M) for b in range(0,M) if ok(multi(M,[(a,b)])[0])]
    print('M',M,g)
    for p in g:
        h=[(a,b) for a in range(0,M) for b in range(0,M) if ok(multi(M,[p,(a,b)])[0])]
        if h: print('   ',p,h)
