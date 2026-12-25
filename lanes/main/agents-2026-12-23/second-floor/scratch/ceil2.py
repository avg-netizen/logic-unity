# ceil2.py: tapes that do not begin with P but reach it (then P is not above them); and what the chain D_k reaches among wider tapes with 5 or 6 rows.
import sys
from rules import *
from fam import D
from over import rc
from ceil import wide
A=S+[((2,3,4,5),1)]; P=D(1)
def ok(X):
    try: return stable(X)
    except Exception: return False
if __name__=='__main__':
    B4=[S+[r] for r in wide(4,6) if ok(S+[r])]
    B5=[X+[r] for X in B4 for r in wide(5,7) if ok(X+[r])]
    print('4 rows',len(B4),'5 rows',len(B5))
    hit=[X for X in B4+B5 if X[:5]!=P and isinstance(rc(X,P,1500),int)]
    print('reach P, not over P:',len(hit),[show(X)[len(show(S))+1:] for X in hit[:20]])
    W5=[X for X in B5 if max(len(r) for r,l in X)>=6]
    g={k:sum(isinstance(rc(D(k),X,1500),int) for X in W5) for k in (1,2,3)}
    print('wide tapes with 5 rows:',len(W5),'reached from D1,D2,D3:',g)
    un=[X for X in W5 if not isinstance(rc(D(3),X,1500),int)]
    # those not reached: do they reach anything above? compare: X reaches D1 or a start tape
    st=[S+[((2,3,4+i,5+i),1) for i in range(k)] for k in (1,2,3)]
    c={}
    for X in un:
        v=tuple(isinstance(rc(X,T,1500),int) for T in st+[P]); c.setdefault(v,[]).append(X)
    for v in c: print('not reached; reach start 1,2,3, P:',v,len(c[v]),[show(X)[len(show(S))+1:] for X in c[v][:6]])
