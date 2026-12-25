"""Program check for finite-tapes-exact: heights and sizes of the names, for exactly the Lean definitions
(RoadWeakBaseGamUpLabDef/LabVal/LabMap/LabSys/BoxDef). 0 = None; a node nd i x y = ('n',i,x,y); a list cons b X = ('c',b,X).
Sizes of values are counted without the dropping in `ins`, so they are upper bounds."""
import random, sys
from functools import lru_cache
sys.setrecursionlimit(100000)
N=lambda i,x,y:('n',i,x,y)
C=lambda b,X:('c',b,X)
def lb(x): return 0 if x is None else x[1]
def t1(x): return None if x is None else x[2]
def t2(x): return None if x is None else x[3]
def hd(X): return X[1]
def tl(X): return X[2]
@lru_cache(None)
def Le(x,y):
    if y is None: return x is None
    j=y[1]
    if j in(3,4) and Le(x,y[2]): return True
    if j in(2,3,4) and Le(x,y[3]): return True
    return x is not None and x[1]==j and Le(x[2],y[2]) and Le(x[3],y[3])
pU=N(1,None,None); pL=N(5,None,None); oL=C(pU,None); o0=N(0,None,None)
pP=lambda X,Y:N(2,X,Y); pW=lambda X:N(3,X,None); pT=lambda A,Q:N(4,A,Q); bx=lambda X:pP(X,oL)
@lru_cache(None)
def q12(t,T):
    if t is None: return None,None
    i=lb(T)
    if T is None or i==1: a=None
    elif i==2: a=pP(Qt(t1(t),t1(T)),t2(T))
    elif i==3: a=pW(Qt(t1(t),t1(T)))
    elif i==4:
        if lb(t)==0: a=pT(t1(T),Qt(t1(t),t2(T)))
        elif lb(t)==2: a=pT(Qt(t1(t),t1(T)),C(pP(t1(T),qs(t2(t),T)),t2(T)))
        else: a=pP(C(pW(C(bx(t1(T)),C(bx(qs(t1(t),T)),C(bx(qs(t2(t),T)),None)))),None),t2(T))
    else: a=pT(C(bx(qs(t1(t),T)),C(bx(qs(t2(t),T)),None)),oL)
    if i==2: b=pP(t1(T),Qt(t2(t),t2(T)))
    elif i==3: b=pP(C(pW(Qt(t1(t),t1(T))),None),C(pP(t1(T),qs(t2(t),T)),None))
    else: b=None
    return a,b
def qs(t,b):
    a,c=q12(t,b); return C(a,C(c,None))
@lru_cache(None)
def Qt(t,X):
    if t is None or X is None: return None
    if lb(t)==0:
        a,c=q12(t1(t),hd(X)); return C(a,C(c,tl(X)))
    return C(hd(X),Qt(t1(t),tl(X)))
@lru_cache(None)
def fp(t,T,x):
    assert t is not None,'t=0 used'
    f,F=fp,Ft; i=lb(T)
    cw=lambda l,r:N(0,N(0,N(0,N(2,l,t1(t1(t1(r)))),None),t2(t1(r))),None)
    l1=lambda b:N(0,N(0,b,o0),None)
    l2=lambda r:N(1,N(0,N(0,r,o0),None),None)
    l3=lambda r:N(1,N(1,N(0,N(0,r,o0),None),None),None)
    b3=lambda:N(0,N(3,t1(f(t,T,t1(x))),t1(f(t,T,t2(x)))),None)
    if i==2:
        if Le(t1(t),t1(x)): return N(1,N(0,N(0,t1(x),F(t2(t),t2(T),t2(x))),None),None)
        return N(0,N(0,F(t1(t),t1(T),t1(x)),t2(x)),None)
    if i==3:
        if x is None: return N(0,None,None)
        if Le(t1(t),t1(x)): return N(1,N(0,N(0,o0,N(0,N(0,t1(x),f(t2(t),T,t2(x))),None)),None),None)
        r=f(t,T,t2(x)); l=F(t1(t),t1(T),t1(x))
        if lb(r)==0: return N(0,N(2,l,t1(r)),None)
        return N(1,N(0,N(0,N(0,N(2,l,t1(t1(t1(t1(r))))),None),t2(t1(t1(r)))),None),None)
    if i==4:
        if lb(t)==0:
            if lb(x)==2: return N(0,N(2,t1(x),t1(f(t,T,t2(x)))),None)
            if lb(x)==3: return b3()
            return N(0,N(0,F(t1(t),t2(T),t1(x)),None),None)
        if lb(t)==2:
            if lb(x)==2:
                if Le(t2(t),t2(x)): return N(0,N(2,F(t1(t),t1(T),t1(x)),t1(f(t,T,t2(x)))),None)
                return N(0,N(0,N(0,N(0,t1(x),f(t2(t),T,t2(x))),None),None),None)
            if lb(x)==3: return b3()
            return N(0,N(0,N(1,t1(x),None),None),None)
        if lb(x)==2: return cw(l1(t1(x)),f(t,T,t2(x)))
        if lb(x)==3:
            if Le(t1(t),t1(x)): return cw(l3(f(t2(t),T,t2(x))),f(t,T,t1(x)))
            return cw(l2(f(t1(t),T,t1(x))),f(t,T,t2(x)))
        return N(0,N(0,o0,t1(x)),None)
    if x is None: return N(0,N(0,o0,None),None)
    if lb(x)==lb(t):
        if Le(t1(t),t1(x)): return N(0,N(2,l2(f(t2(t),T,t2(x))),t1(f(t,T,t1(x)))),None)
        return N(0,N(2,l1(f(t1(t),T,t1(x))),t1(f(t,T,t2(x)))),None)
    return b3()
@lru_cache(None)
def Ft(t,X,x):
    assert t is not None,'t=0 used'
    if lb(t)==0: return fp(t1(t),hd(X),t1(x)) if lb(x)==0 else N(1,x,None)
    return x if lb(x)==0 else N(1,Ft(t1(t),tl(X),t1(x)),None)
# measures
@lru_cache(None)
def hn(x): return 0 if x is None else 1+max(hn(x[2]),hn(x[3]))          # height of an element, by t1,t2
@lru_cache(None)
def nn(x): return 0 if x is None else 1+nn(x[2])+nn(x[3])               # number of nodes
@lru_cache(None)
def H(X):                                                               # height by hd,tl; numerals i count i
    if X is None: return 0
    if X[0]=='c': return 1+max(H(X[1]),H(X[2]))
    return max(1+X[1],2+H(X[2]),3+H(X[3]),4)
@lru_cache(None)
def sL(X): # lz of Vl X, no dropping
    return 1 if X is None else 2+sP(X[1])+sL(X[2])
@lru_cache(None)
def sP(X): # qs of vp X
    Fq=lambda q,s:1+2+q+s          # mv 0 0 q s
    Hq=lambda q,s:Fq(q,s+4)        # ins (at' 0) s
    Nj=Fq(2,5)                     # bound for F 0 (rs 0)
    if X is None: return 2
    i=X[1]
    if i==1: return Nj
    if i==2: return Hq(2,5+Hq(2,sL(X[2]))+Hq(2,sL(X[3])))
    if i==3: return Hq(Nj,sL(X[2]))
    if i==4: return Hq(Hq(2,sL(X[2])),sL(X[3]))
    return 40                      # the constant qs gam
# labels, as elements of pL, and sets of labels: L = tuple of (e,X), last first
def rl(n):
    if n<=0: return None
    k=random.randint(0,n-1); return N(random.choice((3,4)),rl(k),rl(n-1-k))
def Ty(L): return C(pL,None) if not L else Qt(*L[0])
def cd(a,L):
    if not L: return N(0,a,None)
    return Ft(L[0][0],L[0][1],cd(a,L[1:]))
def mm(a,L): return not L or (mm(a,L[1:]) and not Le(L[0][0],cd(a,L[1:])))
def E(L): return sum(hn(e)+1 for e,_ in L)
def M(L): return H(Ty(L))+E(L)
def raw(L): return sum(nn(e) + cells(X) for e,X in L)
@lru_cache(None)
def cells(X): return 0 if X is None else (1+cells(X[1])+cells(X[2]) if X[0]=='c' else 1+cells(X[2])+cells(X[3]))
if __name__=='__main__':
    random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
    R=dict(Ft=0,Qt=0,cd=0,Mq=0,val=0); steps=0; ctl=0; worst=-99; wq=-99; deep=0; mxraw=0; pairs=0
    for run in range(4000):
        L=()
        for d in range(random.randint(1,7)):
            for _ in range(60):
                b=rl(random.randint(max(0,2*d-1),6+3*d))
                if mm(b,L): break
            else: break
            X=Ty(L); e=cd(b,L)
            if cells(X)>200000: break
            steps+=1; deep=max(deep,d+1)
            if hn(e)>hn(b)+1+8*E(L): R['cd']+=1
            for _ in range(6):
                a=rl(random.randint(0,10+3*d))
                if mm(a,L):
                    x=cd(a,L)
                    if not Le(e,x):
                        pairs+=1
                        y=Ft(e,X,x); g=hn(y)-hn(x)
                        worst=max(worst,g/(hn(e)+1))
                        if g>8*hn(e)+8: R['Ft']+=1
                        if g>1: ctl+=1
            L2=((e,X),)+L; Y=Ty(L2)
            g=H(Y)-H(X); wq=max(wq,g/(hn(e)+1))
            if g>12*hn(e)+12: R['Qt']+=1
            if M(L2)>H(X)+E(L)+13*hn(e)+13 : R['Mq']+=1
            if sL(Y)>2**(H(Y)+7): R['val']+=1
            L=L2; mxraw=max(mxraw,raw(L)/max(1,cells(Y)))
    print('steps',steps,'deepest',deep,'codes',pairs,'wrong',R,'| ratio Ft %.2f'%worst,'ratio Qt %.2f'%wq,'| control "codes grow by at most 1": wrong',ctl,'| list of removed labels / set, in cells: up to %.1f'%mxraw)
