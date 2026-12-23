# five-row roots and their relatives: does the first stable tape X0 meet the cone of child 1 before a successor? level argument: row d+1 above the common beginning
from bfsmeet import *
for a in (3,4):
    L=base+(((0,1,2,3,4),2),((0,1,3,4,5),2),((0,1,2,a,5,6),3))
    X0=step(step(L,0),0);X1=step(step(L,1),0)
    d=0
    while X0[d]==X1[d]: d+=1
    # rows that can stand at place d+1 below X1 over the same first d rows
    seen=set();todo=[X1[:d+1]]
    while todo:
        p=todo.pop()
        if p in seen or len(p)<=d or p[:d]!=X1[:d]: continue
        seen.add(p)
        for j in range(3):
            q=step(p,j)
            if q is not None: todo.append(q[:d+1])
    print(a,'common rows',d,'row of X0',X0[d],'rows over the common beginning below X1',[p[-1] for p in seen])
