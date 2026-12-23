from cond2 import *
R=H+(((0,1,2,3,5,6),3),)
X=[step(step(R,i),0) for i in range(3)]
for i in (0,1):
    p=X[i][:8];print('call',i)
    for k in range(14):
        print('  ',case(p),len(p),show(p)[60:]);p=step(p,0)
        if p is None:break
A=[(t,w) for t,w in bfs(X[0][:8],12,60,1500).items() if case(t)=='successor']
for t,w in A: print(w,show(t))
