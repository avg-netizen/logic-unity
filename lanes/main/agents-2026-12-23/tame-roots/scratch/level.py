# level-n chains: from an n-row tape go to the child and, if it is longer, to its first n rows (a stable ranked tape reaches its prefixes)
from cond2 import *
def level(p,n,kmax=14):
    out=[p]
    while len(out)<kmax:
        q=step(p,0)
        if q is None: break
        out.append(q[:n]+(('+%d'%(len(q)-n),0),) if 0 else q[:n]);p=q[:n]
        if len(p)<n: break
    return out
if __name__=='__main__':
  for a in (3,4):
    R=H+(((0,1,2,a,5,6),3),)
    X=[step(step(R,i),0) for i in range(3)]
    d=0
    while X[0][d]==X[1][d]: d+=1
    for n in range(d+1,min(d+4,len(X[0]))+1):
        for i in (0,1):
            print('a',a,'n',n,'call',i)
            for p in level(X[i][:n],n): print('     ',case(p),show(p[:2]+p[d:]))
