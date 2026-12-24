# script.py: is a tape firstRow ++ S with a derivation Script .book S (Lanes/AstraA7/OrbitScript.lean)? parse(P) gives a derivation tree or None.
import sys
from functools import lru_cache
from rules import *
def book(rows):
    """rows: the rows from address 2 on"""
    n=len(rows); at=lambda j: rows[j-2]
    if n==0 or at(2)!=((0,1,2,3),1): return None
    end=n+2
    memo={}
    def block(i,j,k):
        key=('b',i,j,k)
        if key in memo: return memo[key]
        memo[key]=None; r=None
        if k==j+1:
            if at(j)==((0,1,2,i,j,j+1),3): r=('node',i,j)
        elif k>j+1:
            for m in range(j+1,k):
                a=block(i,j,m)
                if a is None: continue
                b=block(j,m,k)
                if b is not None: r=('child',i,j,a,b); break
                if 2<i<j:
                    S=[]
                    ok=True
                    for q in range(m,k):
                        w=[]
                        for x in at(q)[0]:
                            if x==i: w.append(0)
                            elif x==j: w.append(1)
                            elif x>=m: w.append(x-m+2)
                            else: ok=False; break
                        if not ok: break
                        S.append((tuple(w),at(q)[1]))
                    if ok:
                        c=book(S)
                        if c is not None: r=('replay',i,j,a,c); break
        memo[key]=r; return r
    def layer(L,i,k):
        key=('l',L,i,k)
        if key in memo: return memo[key]
        memo[key]=None; r=None
        if k==i+1 and at(i)==((0,1,2,i,i+1),2): r=('root',i)
        elif k==i+2 and at(i)==((0,1,2,i,i+1),2) and at(i+1)==((2,i,i+1,i+2),1): r=('pair',i)
        if r is None:
            for a in L:
                b=block(a,i,k)
                if b is not None: r=('read',a,i,b); break
        if r is None and k>i+1 and L:
            t,l=at(k-1); 
            if t==(0,1,2,L[0],i,k-1,k) and l==3:
                b=block(L[0],i,k-1)
                if b is not None: r=('cap',L[0],i,b)
            if r is None and len(L)>1 and t==(0,1,2,L[1],L[0],i,k-1,k) and l==4:
                b=block(L[0],i,k-1)
                if b is not None: r=('face',L[1],L[0],i,b)
        if r is None and len(L)==1 and L[0]>2:
            for q in range(i+1,k-2): # ribbon: T = rows i..q-1, then node, face, group
                if at(q)==((0,1,2,i,q,q+1),3) and at(q+1)==((0,1,2,L[0],i,q,q+1,q+2),4) and at(q+2)==((i,q,q+1,q+2,q+3),2) and all(at(z)==((i,q,q+1,q+2,z,z+1),3) for z in range(q+3,k)):
                    b=layer(L,i,q)
                    if b is not None: r=('ribbon',L[0],i,q,k-q-3,b); break
        if r is None:
            for m in range(i+1,k):
                a=layer(L,i,m)
                if a is None: continue
                b=layer(L,m,k)
                if b is not None: r=('seq',i,a,b); break
                b=layer((i,)+L,m,k)
                if b is not None: r=('nest',i,a,b); break
        memo[key]=r; return r
    def bk(e):
        key=('k',e)
        if key in memo: return memo[key]
        memo[key]=None
        if e==3: r=('seed',)
        else:
            r=None
            for m in range(e-1,2,-1):
                a=bk(m)
                if a is None: continue
                t=layer((),m,e)
                if t is not None: r=('extend',a,t); break
        memo[key]=r; return r
    return bk(end)
def tape(P): return book(P[1:]) if P[0]==((0,1,2),1) else None
if __name__=='__main__':
    F=S+[((2,3,4,5),1)]
    for t in ['0,1,2,3,4/2 0,1,2,3,4,5/3','0,1,2,3,4/2 2,3,4,5/1','0,1,2,3,4/2 2,3,4,5/1 0,1,2,5,6/2 2,5,6,7/1','0,1,2,3,4/2 0,1,2,3,4,5/3 3,4,5,6/1','0,1,2,3,4/2 0,1,2,3,4,5/3 0,1,2,5,6/2 0,1,2,5,6,7/3']:
        print(t,tape(B+parse(t)))
    O=[l.split(None,3)[3].strip() for l in open('open85.txt')]; N=int(sys.argv[1]); R=int(sys.argv[2]); c=0
    for t in O:
        P=parse(t); hit=None
        for k in range(N+1):
            if len(P)>R: break
            if stable(P):
                d=tape(P)
                if d is not None: hit=(k,len(P),show(P)); break
            if rule(P) in(1,4): break
            P=call(P)
        c+=hit is not None
        print(t[22:],'|',hit,flush=True)
    print(c)
