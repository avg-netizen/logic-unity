"""Criterion (*): c(x1^i G0) and x1^j G0 disjoint for i=1..I, all j>=1, in the limit system.
Automorphisms of the free group on x1..xN (Artin action), pairs (phi, phi^-1); words = tuples of +-k.
G0 = < x2..xm , y_k^(l) (l=1,2, 0<=k<=K) >,  y_k^(l) = x2..x_{n_l+k-1} x_{n_l+k} (..)^-1 ."""
import sys, itertools
from collections import deque
n1,n2,N,m,K=10,20,27,6,4
def red(it):
    o=[]
    for x in it:
        if o and o[-1]==-x:o.pop()
        else:o.append(x)
    return tuple(o)
def inv(w):return tuple(-x for x in reversed(w))
def app(f,w):
    o=[]
    for x in w:
        for y in (f[x] if x>0 else inv(f[-x])):
            if o and o[-1]==-y:o.pop()
            else:o.append(y)
    return tuple(o)
def comp(f,g):return {k:app(f,g[k]) for k in g}
ID={k:(k,) for k in range(1,N+1)}
def sig(i):
    f=dict(ID);f[i]=(i,i+1,-i);f[i+1]=(i,);g=dict(ID);g[i]=(i+1,);g[i+1]=(-(i+1),i,i+1);return f,g
def sh1(f):
    r={1:(1,)}
    for k in range(1,N):r[k+1]=tuple(x+1 if x>0 else x-1 for x in f[k])
    return r
def sh(a):return sh1(a[0]),sh1(a[1])
S1=sig(1)
def star(a,b):
    sb,sa=sh(b),sh(a)
    return comp(comp(comp(a[0],sb[0]),S1[0]),sa[1]),comp(comp(comp(sa[0],S1[1]),sb[1]),a[1])
one=(ID,ID)
def rp(n):
    r=one
    for _ in range(n-1):r=star(one,r)
    return r
def y(n,k):
    p=tuple(range(2,n+k));return p+(n+k,)+inv(p)
G0=[(i,) for i in range(2,m+1)]+[y(n,k) for n in (n1,n2) for k in range(K+1)]
class Fold:
    def __init__(s):s.p=[0];s.e=[{}]
    def new(s):s.p.append(len(s.p));s.e.append({});return len(s.p)-1
    def f(s,x):
        while s.p[x]!=x:s.p[x]=s.p[s.p[x]];x=s.p[x]
        return x
    def merge(s,a,b):
        st=[(a,b)]
        while st:
            a,b=st.pop();a,b=s.f(a),s.f(b)
            if a==b:continue
            s.p[b]=a
            for l,t in s.e[b].items():
                if l in s.e[a]:st.append((s.e[a][l],t))
                else:s.e[a][l]=t
            s.e[b]={}
    def edge(s,a,l,b):
        a,b=s.f(a),s.f(b)
        if l in s.e[a]:s.merge(s.e[a][l],b)
        else:s.e[a][l]=b
        a,b=s.f(a),s.f(b)
        if -l in s.e[b]:s.merge(s.e[b][-l],a)
        else:s.e[b][-l]=a
    def path(s,a,w,b):
        if not w:s.merge(a,b);return
        for x in w[:-1]:c=s.new();s.edge(a,x,c);a=c
        s.edge(a,w[-1],b)
def coset(pre,gens):
    A=Fold();q=0
    for g in gens:A.path(q,g,q)
    st=A.new();A.path(st,pre,q);return A,A.f(st),A.f(q)
def meet(A,B):
    (X,s,q),(Y,s2,q2)=A,B;st=(s,s2);par={st:None};Q=deque([st])
    while Q:
        u=Q.popleft()
        if u==(q,q2):
            w=[];
            while par[u]:u,l=par[u];w.append(l)
            return tuple(reversed(w))
        for l,t in X.e[u[0]].items():
            if l in Y.e[u[1]]:
                v=(X.f(t),Y.f(Y.e[u[1]][l]))
                if v not in par:par[v]=(u,l);Q.append(v)
    return None
def crit(c,I=3,J=4):
    T=[coset((1,)*j,G0) for j in range(1,J+1)]
    im=[app(c[0],g) for g in G0];bad=[]
    for i in range(1,I+1):
        A=coset(app(c[0],(1,)*i),im)
        for j in range(1,J+1):
            w=meet(A,T[j-1])
            if w is not None:bad.append((i,j,w))
    return bad
if __name__=="__main__":
    mx=int(sys.argv[1]);b={'x':one,'b':star(rp(n1),one),'d':star(rp(n2),one)}
    T={1:[(k,v) for k,v in b.items()]}
    for n in range(2,mx+1):
        T[n]=[]
        for i in range(1,n):
            for (s,u) in T[i]:
                for (t,v) in T[n-i]:
                    T[n].append(("(%s%s)"%(s,t),star(u,v)))
    for n in T:
        for s,c in T[n]:
            r=crit(c);print(s,"OK" if not r else "meets, %d of 12, e.g. i=%d j=%d word length %d"%(len(r),r[0][0],r[0][1],len(r[0][2])),flush=True)
