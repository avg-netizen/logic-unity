# the two roots with row 3 = (0,1,2,3,4)/2: from equal-length prefixes of M(E R i), M(E R j), explicit walks to successor tapes that are nested, and the answer of the scan
from un import *
from collections import deque
def scan2(P,Q,xs,ys):
    while True:
        if len(P)<len(Q):
            if not ys: return True
            Q=step(Q,ys[0]);ys=ys[1:]
        elif len(Q)<len(P):
            if not xs: return False
            P=step(P,xs[0]);xs=xs[1:]
        else:
            if not xs: return False
            if not ys:
                return True   # Q is a successor tape at its end: every further walk of P is counted as later/earlier below
            P=step(P,xs[0]);Q=step(Q,ys[0]);xs=xs[1:];ys=ys[1:]
def succs(P,depth,maxlen,cap):
    out=[];dq=deque([(P,())]);seen={P}
    while dq and len(seen)<cap:
        p,w=dq.popleft()
        c=case(p)
        if c=='successor': out.append((p,w))
        if len(w)>=depth or c=='zero': continue
        for j in ((0,1) if c=='limit' else (0,)):
            q=step(p,j)
            if q is None or len(q)>maxlen: continue
            dq.append((q,w+(j,)));seen.add(q)
    return out
H=base+(((0,1,2,3,4),2),((0,1,3,4,5),2))
for a in (3,4):
    R=H+(((0,1,2,a,5,6),3),)
    X=[step(step(R,i),0) for i in range(3)]
    for i in range(3):
        for j in range(3):
            if i==j: continue
            P,Q=X[i],X[j]
            d=0
            while d<min(len(P),len(Q)) and P[d]==Q[d]: d+=1
            for n in range(d+1,min(len(P),len(Q),d+5)+1):
                A=succs(P[:n],9,40,4000);B=succs(Q[:n],9,40,4000)
                bad=[]
                for T1,xs in A:
                    for T2,ys in B:
                        r=None
                        if T1==T2: r=False
                        elif len(T1)<len(T2) and T2[:len(T1)]==T1: r=True
                        elif len(T2)<len(T1) and T1[:len(T2)]==T2: r=False
                        else: continue
                        try: s=scan2(P[:n],Q[:n],xs,ys)
                        except Exception as e: continue
                        if s!=r: bad.append((len(xs)+len(ys),xs,ys,s,r,T1,T2))
                bad.sort(key=lambda z:z[0])
                print('a',a,'calls',i,j,'common',d,'n',n,'succ',len(A),len(B),'bad',len(bad),flush=True)
                for b in bad[:1]: print('    ',b[1],b[2],'scan',b[3],'right',b[4],'\n      P0',show(P[:n]),'\n      Q0',show(Q[:n]),'\n      T1',show(b[5]),'\n      T2',show(b[6]))
