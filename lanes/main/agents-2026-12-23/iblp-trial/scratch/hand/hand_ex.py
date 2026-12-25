"""(Ex): for a medium or long tape row the partner row in X has the same points and step; runs of lane C's Pair/answer from D and p_start"""
import sys,os,time
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from inv import *
st=collections.Counter(); ex={}
def note(k,P,o):
    st[k]+=1
    if k not in ex or len(P.t[0])<len(ex[k][0].t[0]): ex[k]=(P,o)
def qT(t,x): return t[0][x-1][-3]
def q_(X,x): return X[x-1][1][-2]
def chkE(P):
    t=P.t
    for r in range(4,len(t[0])+1):
        A=t[0][r-1][:-1]; l=t[1][r-1]; m=len(A)
        l2,A2,_=P.X[P.phi(r)-1]; m2=len(A2); ty=('short','medium','long')[m-2*l+1]; tx=('short','medium','long')[m2-2*l2+1]
        st[ty+'/'+tx+(' l=1' if l==1 else '')]+=1
        if ty!=tx: note('type',P,(r,))
        if ty=='medium' and A2[m2-l2]!=P.phi(A[m-l]): note('E lim',P,(r,))
        if ty!='short' and A2!=tuple(P.phi(x) for x in A): note('Ex points',P,(r,))
        if ty=='medium' and l>1 and q_(P.X,P.phi(A[l]))!=P.phi(qT(t,A[l])): note('E q',P,(r,))
        if ty!='medium' and (l2!=l or len(A2)!=m): st[ty+' longer in X']+=1
        if ty=='medium' and (l2!=l): st['medium longer in X']+=1; note('medium longer',P,(r,))
        z=P.phi(qT(t,r)); 
        if q_(P.X,P.phi(r))!=z: st['q extra '+ty]+=1; note('q extra '+ty,P,(r,))
if __name__=='__main__':
    rng=random.Random(int(sys.argv[1])); t0=time.time(); cap=int(sys.argv[3])
    while time.time()-t0<float(sys.argv[2]):
        P=Pair(rng.choice((DD,DD,B.P_START)))
        for k in range(400):
            c=B.case(P.t)
            if c=='zero': break
            m=rng.choice((0,1,1,1,2)) if c=='limit' else 1
            if len(tcall(P.t,m)[0][0])>cap:
                if c!='limit': break
                m=0
            Q,why=answer(P,m,0)
            if Q is None: note('fail',P,why); break
            P=Q; st['calls']+=1
            if len(P.t[0])>3 and rng.random()<.2: chkE(P)
    print(dict(st))
    for k,(P,o) in ex.items(): print('--',k,o,'\n   T',sh(P.t)[:1200],'\n   X',shX(P.X[3:])[:1200],'\n  phi',[P.phi(i) for i in range(1,len(P.t[0])+1)])
