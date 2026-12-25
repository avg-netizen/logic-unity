
from star import *
for q in [('m','s','s',('s',),(0,1,1,1,3,2,6,0,3,2)),('m','s','s',('s',),(0,0,1,2,0,4,2))]:
    U=rows(0,q);o,ev,nm=star(U)
    d=len(q[3]);print(q[4]);print('source ',trees(read(d,q[4])))
    for A,E in ev.items():
        pos={e:k for k,e in enumerate(E)};n=len(E);kid=[(nm[e]) not in pos for e in E]
        w=[pos[e] if nm[e] not in pos else n+pos[nm[e]] for e in E];print('reader',w,trees(read(n,w)))
