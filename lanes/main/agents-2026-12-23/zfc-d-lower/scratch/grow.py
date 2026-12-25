"""grow.py: covering diagrams by growth. All diagrams reached from D are built row by row: the one-row extensions of X are
X+r1 > X+r2 > ..., with X+r(k+1) = op(X+r(k),1); r1 is the next row of A[n], n large, for the least A above X.
search(T,maxrows,below): first covering (least number of rows) with ladders, only by diagrams smaller than `below` if given."""
import sys,time; import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from cov import op,S,four,P,D,shX
from iblp import piv,rd,key
from functools import lru_cache
sys.setrecursionlimit(10000)
@lru_cache(None)
def row(A,k):
    """row k (from 1) of A[infinity]"""
    n=1
    while n<12:
        Y=op(A,n)
        if len(Y)>=k: return Y[k-1]
        if piv(A[-1])==0: return None
        n+=1
    return None
@lru_cache(None)
def ext(X,A):
    """pairs (X+r, its A); A=None: X is a beginning of D and rows of D come next"""
    if A is None: r=D[len(X)] if len(X)<len(D) else None
    else: r=row(A,len(X)+1)
    out=[]
    if r is None: return out
    Y=X+(r,); out.append((Y,A))
    while piv(Y[-1])>0:
        Z=op(Y,1)
        if len(Z)!=len(Y): break
        out.append((Z,Y)); Y=Z
    return out
def ladder(X,R,a,l,f,N):
    goal=f[a[-l]]; k=len(a)-l
    def rec(R,e,o):
        L,Q,M=X[R-1]
        if len(Q)<=L or Q[-L-1]!=e or Q[0]!=f[a[0]]: return None
        F={Q[i]:Q[i+L] for i in range(len(Q)-L)}
        if any(F.get(f[a[i]])!=f[a[i+l]] for i in range(k-1)): return None
        o=o+[(e,R)]
        if any(F.get(x)!=y for x,y in o) or any(y not in M for x,y in o[:-1]) or L<2: return None
        if Q[-L]==goal: return [r for _,r in o] if len(Q)==2*L else None
        if len(Q)+1!=2*L: return None
        for c in range(R+1,N+1):
            r=rec(c,Q[-L],o)
            if r: return r
    return rec(R,f[a[-l-1]],[])
def okrow(T,v,X,f):
    l,a,_=T[v-1]; L,Q,_=X[f[v]-1]
    if Q[0]!=f[a[0]]: return False
    F={Q[i]:Q[i+L] for i in range(len(Q)-L)}
    return all(F.get(f[a[i]])==f[a[i+l]] for i in range(len(a)-l))
def lad_ok(T,v,X,f,N):
    l,a,_=T[v-1]
    return not(l>=2 and len(a)==2*l) or ladder(X,f[v],a,l,f,N) is not None
def small(X,below): return below is None or key(X)<key(below)
def search(T,maxrows,below=None,sec=60):
    t0=time.time(); cnt=[0]
    def go(X,A,f,v,left):
        # rows of T before v are placed, all rows of X used so far
        if time.time()-t0>sec: raise TimeoutError
        cnt[0]+=1
        if v>len(T):
            return (X,f) if lad_ok(T,len(T),X,f,len(X)) else (None if left==0 else fill(X,A,f,v,left))
        return fill(X,A,f,v,left)
    def fill(X,A,f,v,left):
        for Y,B in ext(X,A):
            if not small(Y,below): continue
            if v<=len(T):
                g=f+[len(Y)]
                if okrow(T,v,Y,g) and (v==1 or lad_ok(T,v-1,Y,g,len(Y)-1)):
                    z=go(Y,B,g,v+1,left)
                    if z: return z
            if left>0 and len(X)>0:
                z=go(Y,B,f,v,left-1)
                if z: return z
        return None
    for extra in range(0,maxrows-len(T)+1):
        try: z=go((),None,[0],1,extra)
        except TimeoutError: return 'time, more than %d further rows'%(extra-1),cnt[0]
        if z: return z,cnt[0]
    return None,cnt[0]
def settled(T):
    for l,a,_ in T:
        if l>1 and len(a)==2*l:
            u=a[-l]
            while True:
                b=T[u-1][1]; u=b[-2] if len(b)>1 else 0
                if u<=piv((l,a)): break
                return False
    return True
if __name__=='__main__':
    def tp(s): 
        import re
        return tuple((int(l) if l else (1 if len(r.split(','))<=4 else (len(r.split(','))-1)//2),tuple(map(int,r.split(',')))[:-1],()) for r,l in re.findall(r'\(([\d,]+)\)(?:/(\d+))?',s))
    s3='(0,1,2)(0,1,2,3)(0,1,2,3,4)'
    N={'S(2,3,4,5)':s3+'(2,3,4,5)','P':s3+'(2,3,4,5)(2,3,4,5,6)','F':s3+'(2,3,4,5)(0,1,2,4,5,6)/3',
     'G':'(0,1,2)(0,1,2,3)(2,3,4)(3,4,5)(4,5,6)(5,6,7)(6,7,8)(0,1,2,3,8,9)/3(3,4,5,6,8,9,10)/3(6,7,10,11)(0,1,2,10,11,12)/3',
     'G to row 9':'(0,1,2)(0,1,2,3)(2,3,4)(3,4,5)(4,5,6)(5,6,7)(6,7,8)(0,1,2,3,8,9)/3(3,4,5,6,8,9,10)/3',
     'G to row 8':'(0,1,2)(0,1,2,3)(2,3,4)(3,4,5)(4,5,6)(5,6,7)(6,7,8)(0,1,2,3,8,9)/3',
     'p_omega':s3+'(0,1,2,3,4,5)/3','p_BO':s3+'(0,1,2,3,4,5)/2(0,1,2,5,6)(2,5,6,7)(0,1,2,5,7,8)/3',
     'R_1':None}
    for n,s in N.items():
        if not s: continue
        T=tp(s); print(n,shX(T),'settled',settled(T))
        for nm,b in (('below S(2,3,4,5)',four),('below D',None)):
            r,c=search(T,len(T)+9,b,40); print('   ',nm,(shX(r[0]),r[1]) if isinstance(r,tuple) else r,c)
