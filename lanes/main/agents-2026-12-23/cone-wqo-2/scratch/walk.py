# the truncated walk: all tapes with <= L rows of the chain cones, in decreasing order
import sys
from w2 import *
from collections import Counter
def nxt(P,L):
    c=case(P)
    if c=='zero':return None
    if c=='limit':
        j=0;Q=step(P,0)
        while len(Q)<L: j+=1;Q=step(P,j)
        return Q[:L]
    return step(P,0)[:L]
def walk(L):
    P=fam(1)[:L];out=[P]
    while (P:=nxt(P,L)) is not None: out.append(P)
    return out
if __name__=='__main__':
    L=int(sys.argv[1])
    W=walk(L);S=set(W);print('steps',len(W),'distinct',len(S))
    T=Counter(len(P) for P in S)
    early={P[:-1] for P in S if len(P)>2}
    C=Counter(len(P) for P in early)
    print('tapes',[T[k] for k in range(2,L+1)]);print('names',[C[k] for k in range(2,L)])
    print('dead ',[T[k]-C[k] for k in range(2,L)])
