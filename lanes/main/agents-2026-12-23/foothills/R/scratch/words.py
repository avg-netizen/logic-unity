# A map from ordinal notations below Bachmann-Howard (nested.py, atoms E_0) to words with jumps <= 2 (kinds 0, 1), FOR-B.md.
#   python3 words.py B-scratch m K hats   checks on all notations with <= K signs: the words are standard below (0,3) for the
#   bound m (reached by calls) and increase; hats = 1 inserts the extra leaf, hats = 0 not (m = 99: no bound)
import sys, functools
sys.dont_write_bytecode=True
sys.path.insert(0,sys.argv[1])
from nested import *
import nested
from ladder import step
HATS=0; HD=3
def w0(x,z):   # contents of a kind-0 point: list of summands of x
    """x countable -> forest (tuple of (kind, contents))"""
    out=()
    for p,m in OL[x]:
        for _ in range(m): out=app(out,p)
    return out
def app(t,p):
    a=PL[p]
    if a[0]=='E':
        if not t: return epsw(a[2])
        return t+((0,w0(one(p),0)),)          # w^e = e
    if not t:                                 # w^a above an epsilon number: that number first, then w^a
        q=p
        while PL[q][0]=='w' and PL[q][1]!=Z: q=OL[PL[q][1]][0][0]
        if PL[q][0]=='E': t=epsw(PL[q][2])
    return t+((0,w0(a[1],0)),)
def epsw(Zz):
    """the word of E_0(Zz)"""
    L=OL[Zz]; p,m=L[-1]; rest=mkO(L[:-1]+(((p,m-1),) if m>1 else ())); Y=lg(p)
    t=()
    if rest!=Z:
        lo=EP(0,rest)
        # greatest countable parameter of Y
        par=atomsin(Y,0,[]); big=max(par,key=functools.cmp_to_key(cmpO)) if par else None
        if big is None or cmpO(big,rest)<=0: t=epsw(rest)
    return t+((1,cont(Y,2)),)
def cont(Y,d):
    """contents of a kind-1 point of depth d-1 with exponent Y >= Omega: Y = Omega + sum"""
    r=lsub(Om(1),Y); it=[]
    for p,m in OL[r]:
        e=lg(p)
        for _ in range(m): it.append(((1,cont(e,d+1)),e) if level(e)==1 else ((0,w0(e,0)),None))
    out=[]
    for i,(q,e) in enumerate(it):
        out.append(q)
        # a child of kind 1 at depth d >= HD whose contents hold a point of kind 1, not followed by a greater one than a leaf
        if HATS and d>=HD and e is not None and any(c[0]==1 for c in q[1]):
            nx=it[i+1][1] if i+1<len(it) else None
            if nx is None or nx==Om(1): out.append((1,()))
    return tuple(out)
def letters(F,base):
    o=()
    for k,X in F: o+=(base+k+1,)+letters(X,base+k+1)
    return o
def std(x,N,m):
    w=(0,N)
    while w>x:
        if w[-1]==0: y=w[:-1]
        else:
            n=1
            while True:
                y=step(w,n,m)
                if y>=x or len(y)>len(x)+60: break
                n+=1
        if y<x: return False
        w=y
    return w==x
def run(m,K,hats,quiet=False):
    global HATS
    HATS=hats; S=nested.Sys(2,"F").size(); N=[x for x in notations(K,2,S) if x!=Z]
    prev=None; bad=[]; ns=[]
    for x in N:
        w=(0,)+letters(w0(x,0),0)
        if prev and prev[1]>=w: bad.append((show(prev[0]),prev[1],show(x),w))
        if not std(w,3,m): ns.append((show(x),w))
        prev=(x,w)
    print("m",m,"signs <=",K,"hats",hats,"notations",len(N),"order wrong",len(bad),"not standard",len(ns),bad[:2],ns[:3])
if __name__=="__main__": run(int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
