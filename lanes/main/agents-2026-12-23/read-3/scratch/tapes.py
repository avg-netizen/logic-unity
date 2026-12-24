# Second reading of least-eps0: valid tapes with 2, 3, 4 rows and their runs, written from the wording in RoadCrossRootPlain.lean only (no program of the lane used).
import sys
from itertools import combinations
sys.setrecursionlimit(100000)
two=(((0,1,2),1),((0,1,2,3),1))
def steps(n):
    if n==4: return [1]
    if n%2==1: return [(n-1)//2]
    return [n//2-1,n//2]
def rows(i):   # rows number i: increasing, at least 3 entries, last two i,i+1, the others below i
    for k in range(1,i+1):
        for c in combinations(range(i),k):
            t=c+(i,i+1)
            for s in steps(len(t)): yield (t,s)
def tapes(n):
    if n==2: return [two]
    return [P+(r,) for P in tapes(n-1) for r in rows(n)]
def fe(t,k): return t[len(t)-k] if 0<=len(t)-k<len(t) else 0
def copy(P):
    t,l=P[-1]; a=fe(t,l+2); b=fe(t,l+1)
    if a==0: return None
    pos={x:i for i,x in enumerate(t)}
    d=fe(t,2)-a; out=[]
    for r,s in P[a-1:b-1]:
        q=[]
        for x in r:
            if x>=a: q.append(x+d)
            elif x<t[0]: q.append(x)
            elif x in pos:
                j=pos[x]+l; q.append(t[j] if j<len(t) else 0)
            else: return None
        out.append((tuple(q),s))
    return P[:-1]+tuple(out)
def met(P,p,x):
    y=fe(P[x-1][0],3)
    return met(P,p,y)+[y] if p<y<x else []
def complete(P,i):
    t,l=P[i-1]; A=t[:l]; M=t[l:][:l-1]
    T=tuple(met(P,t[l-1],t[l])); u=len(T)
    if not T: return P
    f=lambda r:(tuple(x+u if x>i else x for x in r[0]),r[1])
    return P[:i-1]+tuple((A+T[:r]+M+tuple(range(i,i+r+1)),l+r) for r in range(1,u+1))+((A+T+M+tuple(range(i,i+u+2)),l+u),)+tuple(f(r) for r in P[i:])
def completeAll(P):
    for i in [i for i in range(len(P),0,-1) if len(P[i-1][0])%2==1 and len(P[i-1][0])>3]: P=complete(P,i)
    return P
def rule(P):
    t,l=P[-1]
    if len(P)==2: return 1,None
    C=copy(P)
    if C is None: return 2,None
    if t[:3]==(0,1,2) and len(t)==5: return 3,None
    if t[:3]==(0,1,2) and len(t)==6 and l==3: return 4,None
    return 5,C
def run(P,steps,maxrows):
    n=0;k=0
    while k<steps:
        r,C=rule(P)
        if r==1: return ('rank',n,k)
        if r==4: return ('limit',n,k,P if len(P)<9 else len(P))
        if r in(2,3): P=P[:-1]; n+=(r==3)
        else: P=completeAll(C)
        if len(P)>maxrows: return ('long',n,k,len(P))
        k+=1
    return ('steps',n,k,len(P))
if __name__=='__main__':
    from collections import Counter
    for n in (2,3,4):
        T=tapes(n); assert len(set(T))==len(T)
        c=Counter()
        for P in T:
            r=run(P,8000,4000)
            low=all(len(x[0])<=4 for x in P[:-1])
            key=('third row short' if low else 'third row (0,1,2,3,4)',r[0],r[1])
            c[key]+=1
            if r[0]!='rank' or not low: print(n,P[2:],r)
        print(n,len(T),dict(c))
