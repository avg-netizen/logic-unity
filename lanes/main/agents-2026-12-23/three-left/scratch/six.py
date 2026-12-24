# six.py: all stable tapes S + three rows (any width up to 8) that do not begin with P: does one reach P or a start tape with 3 pairs ?
from rules import *
from fam import D
from over import rc
from ceil import wide
from ceil3 import ok
import time
P=D(1); A=P[:4]; t0=time.time()
B4=[S+[r] for r in wide(4,6) if ok(S+[r])]; tot=0; hit=[]; un=0
for X in B4:
    for r in wide(5,7):
        Y=X+[r]
        if not ok(Y) or Y==P: continue
        for q in wide(6,8):
            Z=Y+[q]
            if not ok(Z): continue
            tot+=1; v=rc(Z,P,400)
            if isinstance(v,int): hit.append(show(Z)[len(show(S))+1:])
            elif v is not None: un+=1
    print(show(X)[-12:],tot,len(hit),un,int(time.time()-t0),flush=True)
print('6 rows, not over P:',tot,'reach P:',len(hit),hit[:30],'undecided',un)
