"""Raised copies that pass over at most m points.  Leaf with jump j: go up from the parent, pass over points with jump >= j,
at most m of them (none for j = 1); copy from the point where one stops.
Values: sums of p0(X) = psi_0(X), p1(X) = psi_1(X) = omega^(Omega+X).  Test on the calls of (0,N)."""
import sys
from functools import lru_cache
def par(w,i):
    for q in range(i-1,-1,-1):
        if w[q]<w[i]: return q
def jump(w,i):
    q=par(w,i); return w[i]-w[q] if q is not None else w[i]+1
def root(w,m):
    i=len(w)-1; j=jump(w,i); c=par(w,i); k=0
    if j>1:
        while k<m and par(w,c) is not None and jump(w,c)>=j: c=par(w,c); k+=1
    return c
def step(w,n,m):
    if w[-1]==0: return w[:-1]
    c=root(w,m); t=w[c:-1]; d=w[-1]-1-w[c]
    return w[:c]+sum((tuple(x+i*d for x in t) for i in range(n)),())
# terms
def cmp(x,y):
    for s,t in zip(x,y):
        if s[0]!=t[0]: return 1 if s[0]>t[0] else -1
        c=cmp(s[1],t[1])
        if c: return c
    return (len(x)>len(y))-(len(x)<len(y))
def add(x,y):
    if not y: return x
    return tuple(s for s in x if cmp((s,),(y[0],))>=0)+y
OM=((1,()),)
def wpow(Y): # omega^Y for Y >= Omega
    return ((1,Y[1:] if Y[0]==OM[0] else Y),)
def G(t,o):   # arguments of p0 inside
    for i,X in t:
        if i==0: o.append(X)
        G(X,o)
    return o
def p0(X):
    """psi_0(X).  If X lies in a gap (some psi_0(Z) with Z >= X inside): B = shortest beginning of Z that is >= X, the end of the
    gap; the value is psi_0(B) if X is a single chain down to psi_0(B), else one counts on from there: psi_0(B+X)."""
    pre=()
    for _ in range(20):
        g=[Y for Y in G(X,[]) if cmp(Y,add(pre,X))>=0]
        if not g: return (0,add(pre,X))
        Z=g[0]
        for Y in g: Z=Y if cmp(Y,Z)>0 else Z
        W=add(pre,X)
        B=next(Z[:q] for q in range(1,len(Z)+1) if cmp(Z[:q],W)>=0)
        t=X[-1:]
        while len(t)==1 and t[0]!=(0,B): t=t[0][1]
        if len(t)==1 and (len(X)==1 or cmp(add(pre,X[:-1]),B)<0 and len(X)==1): return (0,B)
        pre=B
    raise Exception("gap")
def start(j,r):
    Y=OM*j
    for _ in range(r): Y=wpow(Y)
    return Y
def forest(w):
    """list of (jump, children)"""
    out=[]; st=[]
    for i,x in enumerate(w):
        nd=[jump(w,i),[]]
        while st and st[-1][0]>=x: st.pop()
        (st[-1][1][1] if st else out).append(nd); st.append((x,nd))
    return out
def arg(L,m):
    s=()
    for q,(j,S) in enumerate(L):
        s=add(s, (p0(arg(S,m)),) if j==1 else high(j-1,S,m,m,[L[:q+1]]))
    return s
def val(L,m):
    k=max([q+1 for q,(j,S) in enumerate(L) if j>1],default=0)
    s=(p0(arg(L[:k],m)),) if k else ()
    for j,S in L[k:]: s=add(s,(p0(arg(S,m)),))
    return s
def high(j,S,r,m,path,force=False): return wpow(highY(j,S,r,m,path,force))
def highY(j,S,r,m,path,force=False):
    """path: the lists of children on the way down, each cut off after the point in question"""
    hi=any(q[0]>1 for q in S)
    if r==0:
        Y=OM*j
        if force or hi: Y=add(Y,val(S if m==0 else path[1],m))
        else: Y=add(Y,val(S,m))
        return Y
    Y=start(j,r)
    for q,(i,R) in enumerate(S):
        if i==1: Y=add(Y,(p0(arg(R,m)),))
        elif i-1<=j or r==1: Y=add(Y,high(min(i-1,j),R,r-1,m,path+[S[:q+1]],force=(i-1>j)))
        else: # a point with a greater jump: as if the parent stood here again, r-1 times, around the value of the whole
            C=wpow(add(OM*j,val(path[1]+[] if len(path)>1 else S[:q+1],m)))
            for t in range(1,r): C=wpow(add(highY(j,S[:q],t,m,path+[S[:q]]*(r-t)),C))
            Y=add(Y,C)
    return Y
def show(t):
    if not t: return "0"
    if all(s==(0,()) for s in t): return str(len(t))
    return "+".join(("W" if s==(1,()) else "p%d(%s)"%(s[0],show(s[1]))) for s in t)
def test(N,m,maxlen,cnt):
    seen={(0,N)}; todo=[(0,N)]
    while todo and len(seen)<cnt:
        w=todo.pop(0)
        for n in (1,2,3):
            y=step(w,n,m)
            if y and len(y)<=maxlen and y not in seen: seen.add(y); todo.append(y)
    ws=sorted(seen); V={w:arg(forest(w),m) for w in ws}
    bad=[(a,b) for a,b in zip(ws,ws[1:]) if cmp(V[a],V[b])>=0]
    # every smaller standard word is passed by a call
    miss=0
    for k,x in enumerate(ws[1:],1):
        z=ws[k-1]
        if x[-1]==0: continue
        if not any(cmp(V[z],arg(forest(step(x,n,m)),m))<=0 for n in (1,2,3,4,5,6)): miss+=1
    print("m",m,"start",(0,N),"words",len(ws),"order wrong",len(bad),"not passed",miss, bad[:3]); return ws,V
if __name__=="__main__":
    a=[int(x) for x in sys.argv[1:]]
    test(*a)
