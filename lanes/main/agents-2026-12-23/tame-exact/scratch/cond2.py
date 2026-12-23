# as cond.py, with the exact scan (drops included) and order of targets by explicit reachability
from un import *
from collections import deque
import sys
def drops(P,xs):
    while xs:
        if case(P)!='M': return True
        P=step(P,xs[0]);xs=xs[1:]
        if P is None: return False
    return False
def scan3(P,Q,xs,ys):
    while True:
        if len(P)<len(Q):
            if not ys: return True
            Q=step(Q,ys[0]);ys=ys[1:]
        elif len(Q)<len(P):
            if not xs: return False
            P=step(P,xs[0]);xs=xs[1:]
        else:
            if not xs: return False
            if not ys: return drops(P,xs)
            P=step(P,xs[0]);Q=step(Q,ys[0]);xs=xs[1:];ys=ys[1:]
def bfs(P,depth,maxlen,cap):
    out={P:()};dq=deque([P])
    while dq and len(out)<cap:
        p=dq.popleft();w=out[p];c=case(p)
        if len(w)>=depth or c=='zero': continue
        for j in ((0,1,2) if c=='limit' else (0,)):
            q=step(p,j)
            if q is None or len(q)>maxlen or q in out: continue
            out[q]=w+(j,);dq.append(q)
    return out
H=base+(((0,1,2,3,4),2),((0,1,3,4,5),2))
if __name__=='__main__':
  a=int(sys.argv[1]);I=[tuple(map(int,z)) for z in sys.argv[2].split(',')];depth=int(sys.argv[3]);cap=int(sys.argv[4])
  R=H+(((0,1,2,a,5,6),3),)
  X=[step(step(R,i),0) for i in range(4)]
  desc={}
  def D(T):
    if T not in desc: desc[T]=set(bfs(T[:-1],12,60,3000))
    return desc[T]
  for i,j in I:
    P,Q=X[i],X[j];d=0
    while d<min(len(P),len(Q)) and P[d]==Q[d]: d+=1
    for n in range(d+1,min(len(P),len(Q),d+4)+1):
        A=[(t,w) for t,w in bfs(P[:n],depth,60,cap).items() if case(t)=='successor']
        B=[(t,w) for t,w in bfs(Q[:n],depth,60,cap).items() if case(t)=='successor']
        bad=[];dec=0
        for T1,xs in A:
            for T2,ys in B:
                if T1==T2: r=False
                elif T1 in D(T2): r=True
                elif T2 in D(T1): r=False
                else: continue
                dec+=1
                s=scan3(P[:n],Q[:n],xs,ys)
                if s!=r: bad.append((len(xs)+len(ys),xs,ys,s,r,T1,T2))
        bad.sort(key=lambda z:z[0])
        print('a',a,'calls',i,j,'common',d,'n',n,'succ',len(A),len(B),'decided',dec,'bad',len(bad),flush=True)
        for b in bad[:2]: print('    ',b[1],b[2],'scan',b[3],'right',b[4],'\n      P0',show(P[:n]),'\n      Q0',show(Q[:n]),'\n      T1',show(b[5]),'\n      T2',show(b[6]),flush=True)
