"""Section 1 of EXPOSITION.md, programmed from its words only (not from the Lean source); then compared with code/blp.py if present."""
import sys, itertools, random
sys.setrecursionlimit(100000)
B=[((0,1,2),1),((0,1,2,3),1)]
def valid(P):
    if P[:2]!=B: return False
    for i,(t,l) in enumerate(P,1):
        n=len(t)
        if n<3 or any(a>=b for a,b in zip(t,t[1:])) or t[-2:]!=(i,i+1): return False
        if n%2: ok=(l==(n-1)//2)
        elif n==4: ok=(l==1)
        else: ok=l in (n//2,n//2-1)
        if not ok: return False
    return True
def copy(P):
    t,l=P[-1]; a,b=t[-(l+2)],t[-(l+1)]
    if a==0: return None
    out=[]
    for s,k in P[a-1:b-1]:
        r=[]
        for x in s:
            if x>=a: r.append(x+t[-2]-a)
            elif x<t[0]: r.append(x)
            elif x in t: r.append(t[t.index(x)+l])
            else: return None
        out.append((tuple(r),k))
    return P[:-1]+out
def complete(P,i):
    t,l=P[i-1]
    p=t[l-1]; x=t[l]; T=[]
    while True:
        x=P[x-1][0][-3]
        if x<=p: break
        T.append(x)
    if not T: return P
    T.sort(); u=len(T)
    mid=t[l:2*l]
    new=[(t[:l]+tuple(T[:r])+mid+tuple(range(i+1,i+r+1)),l+r) for r in range(1,u+1)]
    new.append((t[:l]+tuple(T)+mid+tuple(range(i+1,i+u+2)),l+u))
    rest=[(tuple(x+u if x>i else x for x in s),k) for s,k in P[i:]]
    return P[:i-1]+new+rest
def step5(P):
    Q=copy(P)
    for i in range(len(Q),0,-1):
        if len(Q[i-1][0])>3 and len(Q[i-1][0])%2: Q=complete(Q,i)
    return Q
def kind(P):
    if len(P)==2: return 1
    if copy(P) is None: return 2
    t,l=P[-1]
    if t[:3]==(0,1,2) and len(t)==5: return 3
    if t[:3]==(0,1,2) and len(t)==6 and l==3: return 4
    return 5
def children(P,m):
    k=kind(P)
    if k in (2,3): return P[:-1]
    if k==5: return step5(P)
    a=P[-1][0][3]; Q=P[:-1]
    for _ in range(m):
        n=len(Q); Q=copy(Q+[((a,n+1,n+2),1)])
    return Q
def rank(P,trace=False,limit=10**5):
    r=0
    for _ in range(limit):
        k=kind(P)
        if trace: print(' ',k,''.join('('+','.join(map(str,t))+')'+('/%d'%l if len(t)>5 and len(t)%2==0 else '') for t,l in P))
        if k==1: return r
        if k==4: return ('limit+',r)
        if k==3: r+=1
        P=children(P,1)
    return None
def T(s):
    P=[]
    for q in s.replace(' ','')[1:].split('('):
        a,b=q.split(')'); t=tuple(map(int,a.split(',')))
        P.append((t,int(b[1:]) if b else (1 if len(t)==4 else (len(t)-1)//2)))
    return P
if __name__=='__main__':
    for s in sys.argv[1:]:
        P=T(s); print(s,valid(P)); print(rank(P,True,60))
