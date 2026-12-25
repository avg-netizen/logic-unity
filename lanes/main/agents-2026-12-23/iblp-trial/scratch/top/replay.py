"""Replay with blp.py, iblp.py and inv.py (lane C), from D, of the counterexamples found by the C++ search. A path is a list of k: make the next call
(at a limit tape with m large enough), then keep the first k rows of the tape and the block of each of them in X.
  (Ex), (Sep): tape G, path EX.    (Top) in its first form: path TOP."""
import sys,os
sys.dont_write_bytecode=True
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from inv import *
EX=[6,6,6,6,7,9]+[10]*10
TOP=[7]*8+[9,15,19,19,19]+[22]*7+[26,26,27]
def step(P,k,m=None):
    c=B.case(P.t)
    if m is None:
        m=1
        while c=='limit' and len(call(P.t,m)[0])<k: m+=1
    Q,why=answer(P,m,0)
    if Q is None: return None,why
    assert not check(Q)
    n=len(Q.t[0])
    if n>k: Q=Pair((Q.t[0][:k],Q.t[1][:k]),Q.X[:Q.pi[k]],{i:Q.pi[i] for i in range(1,k+1)})
    return Q,None
def show(P): print('  T',sh(P.t)); print('  X',shX(P.X[3:])); print('  phi',[P.phi(i) for i in range(1,len(P.t[0])+1)])
def go(path):
    P=Pair(DD)
    for i,k in enumerate(path):
        Q,why=step(P,k)
        if Q is None: print('stopped at call',i+1,why); break
        P=Q
    return P
if __name__=='__main__':
    print('== (Ex), (Sep): G after',len(EX),'calls'); P=go(EX); show(P); r,l=P.t[0][-1],P.t[1][-1]
    y1,y0=9,7; a0=P.t[0][y0-1]; k=len(a0)-1-P.t[1][y0-1]
    print('  control row',r,'pivot',r[-l-2],'min',r[0],'; row',y1,'=',P.t[0][y1-1],'medium, contains',y0,'; row',y0,'=',a0,'short, pivot',a0[k-1],'lim',a0[k])
    Q,_=answer(P,1,0); print('  after the call:'); show(Q); n=len(Q.t[0]); print('  tape row',n,Q.t[0][-1],'; its row in X:',shX((Q.X[Q.phi(n)-1],)))
    print('== (Top): tape after',len(TOP),'calls'); P=go(TOP); show(P)
    t=P.t; n=len(t[0]); r0=26; A=t[0][r0-1]; l=t[1][r0-1]; p,L=A[l-1],A[l]
    u=B.copied(t); i=n-1+r0-t[0][-1][-t[1][-1]-2]; new=u[0][i]; s=u[0][new[l]-1][-3]
    X=P.X[:P.phi(n)]; Y=expandX(X,1); N=P.phi(n); f=lambda x:fmap(X[-1],N,x)
    w=X[P.phi(r0)-1]; first=N-piv(X[-1])+P.phi(r0)
    print('  row',r0,'=',A,'medium, pivot',p,'lim',L,'; copy',new,'; highest new point s =',s,', phi(s) =',P.phi(s),', phi(pivot of the copy) =',P.phi(new[l-1]))
    print('  first X-row of the copy: ',shX((Y[N-1],)),' other rows of the block:',shX(Y[N:N+2]))
    bad=[x for x in Y[N-1][1] if P.phi(new[l-1])<x<=P.phi(s)]; print('  points of the first row in (phi(pivot), phi(s)]:',bad,'-> (Top) in the first form',('FAILS' if bad else 'holds'))
    print('  pivots in the block:',[piv(y) for y in Y[N-1:N+2]],'; new rows of T',call(t)[0][n-1:])
