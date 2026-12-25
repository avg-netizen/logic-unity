import sys; sys.path.insert(0,'.')
from rep import *
a=lambda t:tuple(tuple(map(int,c)) for c in t.split())
for s,k in(("00 11 22 22",4),("00 11 22 32",4),("00 11 22 33",4)):
    A=a(s);p=build(A);print(ms(A),'[1]',ms(expand(A,1)))
    for _ in range(k):
        print('  ',B.case(p)[0],' '.join('%d:%s'%(i+4,x) for i,x in enumerate(sh(p).split()))); 
        p=call(p)
