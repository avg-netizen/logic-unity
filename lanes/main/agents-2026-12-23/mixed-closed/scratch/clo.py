"""clo.py N B S: closed sets of critical names < N by "least continuations", tested on all sets with at most S points < B.
row(s,l): some word has critical name s[0] and sends s[i] to s[i+l]. diagram(X): all rows with >= 3 entries and an allowed step, by places.
next(s,l): least d > max s with row(s+(d,),l). X closed: next(s,l) in X whenever it is <= max X (s in X, at least two entries)."""
import sys, itertools, functools
N,B,S=map(int,sys.argv[1:4]);M=2**N
R=[None]*(M+1)
def ap(a,b):
    if a==M: return b
    p=R[a];return p[(b-1)%len(p)]
for a in range(M-1,0,-1):
    x=a+1;per=[x]
    while x!=M: x=ap(x,a+1);per.append(x)
    R[a]=per
v2=lambda x:(x&-x).bit_length()-1
A={}
for a in range(1,M): A.setdefault(v2(a),set()).add(tuple(v2(ap(a,2**k)) for k in range(N)))
steps=lambda n:[(n-1)//2] if n%2 else [1] if n==4 else [n//2,n//2-1]
@functools.lru_cache(None)
def row(xs,l): return any(all(f[xs[i]]==xs[i+l] for i in range(len(xs)-l)) for f in A[xs[0]])
@functools.lru_cache(None)
def nxt(s,l):
    for d in range(s[-1]+1,N):
        if row(s+(d,),l): return d
    return None
def subs(X,k): return (s for n in range(k,len(X)+1) for s in itertools.combinations(X,n))
def diagram(X): return frozenset((tuple(X.index(i) for i in s),l) for s in subs(X,3) for l in steps(len(s)) if row(s,l))
def missing(X):
    m=X[-1]
    return {d for s in subs(X,2) for l in steps(len(s)+1) for d in [nxt(s,l)] if d is not None and d<=m and d not in X}
def hull(X):
    X=tuple(sorted(X))
    while True:
        m=missing(X)
        if not m: return X
        X=tuple(sorted(set(X)|m))
if __name__=='__main__':
    D={};nc=0;tot=0
    for n in range(1,S+1):
        for X in itertools.combinations(range(B),n):
            c=not missing(X);tot+=1;nc+=c
            D.setdefault((n,diagram(X)),([],[]))[0 if c else 1].append(X)
    print('sets',tot,'closed',nc,'diagrams',len(D))
    mix=[(k,v) for k,v in D.items() if v[0] and v[1]]
    print('diagrams with a closed and a not closed copy:',len(mix))
    for (n,d),(a,b) in mix[:8]: print(n,sorted(d),'closed',a[:4],'not closed',b[:4])
    nl=0;ex=[]
    for (n,d),(a,b) in D.items():
        if a:
            g=tuple(min(x[i] for x in a) for i in range(n))
            if g not in a: nl+=1;ex.append((n,sorted(d),a[:6]))
    print('diagrams of closed sets',sum(1 for a,b in D.values() if a),'without a least closed copy in range:',nl)
    for e in ex[:6]: print(e)
    print('hulls:',{X:hull(X) for X in [(0,3),(0,1,3),(0,2,3),(0,5),(0,1,2,4),(0,1,2,4,B-1),(2,3,7)]})
    print('least chart of base+(0,3,4)', hull((0,1,2,4,8)))
