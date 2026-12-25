"""The outside operation on iBLP diagrams, written anew from the definitions (Qi's text sources/qi-repo-definitions-of-iblp.txt, Definitions 6-15,
and the reading of hzyhhzy's IBLP030.lean, section Raw; no code copied). A row is (l, points, marks), points and marks sorted tuples.
A tape row s/l is read as (l, s without its last entry, no marks)."""
import sys; sys.path.insert(0,'.')
from tp import *
def rd(t): return tuple((l,r[:-1],()) for r,l in zip(*t))
def back(X): return tuple(r[1]+(i+2,) for i,r in enumerate(X)),tuple(r[0] for r in X)
def piv(r): k=len(r[1])-r[0]-1; return r[1][k] if k>=0 else 0
def fmap(C,N,x):
    l,a,_=C; p=piv(C)
    if x<a[0]: return x
    if x>=p: return x+N-p
    return a[a.index(x)+l] if x in a and a.index(x)+l<len(a) else None
def tr(X,r,b):
    """from b along the pivots down to the point l places before b"""
    k=r[1].index(b)-r[0]
    if k<0: return None
    out=[b]
    while out[-1]>r[1][k]: out.append(piv(X[out[-1]-1]))
    return out if out[-1]==r[1][k] else None
def copy1(X):
    n=len(X);C=X[-1];p=piv(C)
    if p<1: return None
    new=[]
    for s in range(p,n+1):
        r=X[s-1]; pts=[fmap(C,n,x) for x in r[1]]
        if None in pts: return None
        mk=[]
        for b in r[2]:
            t=tr(X,r,b)
            if t is None: continue
            low=[x for x in t if x<p]
            if not low or (len(t)>1 and t[-2]>=p): ok=True
            else:
                v=low[0]; q=r[1].index(b)-r[0]+1
                fv=fmap(C,n,v); ok=v<C[1][0] or (fmap(C,n,r[1][q])<=C[1][0] and fv in C[2])
            if ok: mk.append(fmap(C,n,b))
        new.append((r[0],tuple(pts),tuple(sorted(mk))))
    return X[:-1]+tuple(new)
def native(X,r,N):
    l,a,mk=r
    if len(a)>2*l or l==1: return [r],[]
    p=piv(r);u=a[len(a)-l];s=[]
    while True:
        w=X[u-1][1]; u=w[-2] if len(w)>1 else 0
        if u<=p: break
        s.append(u)
    s=sorted(s);t=len(s)
    if not t: return [r],[]
    out=[(l+t,tuple(sorted(set(a)|set(s)|set(range(N+1,N+t+1)))),tuple(sorted(set(mk)|set(range(N,N+t)))))]
    for i in range(t,0,-1):
        L,A,Mk=out[0]; A=list(A); med=i==t and len(a)==2*l
        cut=A[len(A)-L]
        A.remove(N+i)
        if not med: A.remove(cut); L-=1
        out.insert(0,(L,tuple(A),tuple(x for x in Mk if x!=N+i-1)))
    return out,s
def markc(X,book,r):
    l,a,mk=r;add=[];nm=[];L=l
    for b in mk:
        t=tr(X,r,b)
        if not t or len(t)<2: continue
        s=book[t[-2]-1]
        if s: add+=s; nm+=range(b+1,b+len(s)+1); L+=len(s)
    return (L,tuple(sorted(set(a)|set(add)|set(nm))),tuple(sorted(set(mk)|set(nm)))) if add else r
def expandX(X,m):
    """E(X,m)"""
    n=len(X)
    if m==0 or piv(X[-1])==0: return X[:-1]
    Y=X
    for _ in range(m):
        Y=copy1(Y)
        if Y is None: return None
    src=list(Y[n-1:-1]);D=list(X[:-1]);book=[[] for _ in D]
    while src:
        r=markc(D,book,src.pop(0));N=len(D)+1; fam,s=native(D,r,N);D+=fam;book+=[s]+[[]]*(len(fam)-1)
        if s:
            f=lambda v:v+len(s) if v>N else v
            src=[(q[0],tuple(map(f,q[1])),tuple(map(f,q[2]))) for q in src]
    return tuple(D)
def shX(X): return ' '.join('%d[%s]'%(r[0],','.join(str(x)+('*' if x in r[2] else '') for x in r[1])) for r in X)
def key(X): return [tuple(reversed(r[1][r[0]:]))+r[1][:1] for r in X]
DD=T((2,3,4,5),(2,3,4,5,6),(4,5,6,7))
