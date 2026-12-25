"""Tapes: Qi's operations (tracks/A-reflection-algebra/code/blp.py), order inside one cone, two-row matrices (BM4)."""
import sys, functools
sys.path.insert(0,'/home/other/storage/projects/palace2/projects/logic-unity/tracks/A-reflection-algebra/code')
sys.setrecursionlimit(100000)
import blp as B
S=((0,1,2),(0,1,2,3),(0,1,2,3,4)),(1,1,2)
def T(*rs):
    """rows after the stem; default step len//2 (odd), 1 (len 4), len//2 (even)"""
    r=list(S[0]);s=list(S[1])
    for x in rs:
        r.append(tuple(x)); n=len(x); s.append(1 if n==4 else n//2)
    return tuple(r),tuple(s)
C8=T((0,1,2,3,4,5),(3,4,5,6),(3,4,5,6,7),(5,6,7,8),(0,1,2,6,8,9))
def norm(p):
    """follow rules 2 and 5 until zero, successor or limit"""
    while True:
        c=B.case(p)
        if c=='del': p=B.delete(p)
        elif c=='M': p=B.M(p)
        else: return p,c
def call(p,m=1):
    c=B.case(p)
    if c=='zero': return None
    if c in('del','successor'): return B.delete(p)
    if c=='M': return B.M(p)
    return B.E(p,m)
def cone(p,L,mm=2,cap=10**6):
    """normalised tapes below p with at most L rows, met through calls m<=mm and longer tapes up to 3L"""
    seen=set();st=[norm(p)[0]]
    while st and len(seen)<cap:
        q=st.pop()
        if q in seen: continue
        seen.add(q)
        c=B.case(q)
        if c=='zero': continue
        for m in ([0] if c!='limit' else range(mm+1)):
            r=call(q,m)
            if len(r[0])<=3*L:
                r=norm(r)[0]
                if len(r[0])<=3*L: st.append(r)
    return seen
def nextrow(pre,r,s):
    q=(pre[0]+(r,),pre[1]+(s,))
    c=B.case(q)
    if c in('del','successor','zero'): return None
    r2=call(q,1)
    n=len(pre[0])
    if len(r2[0])<=n or r2[0][:n]!=pre[0]: return None
    return r2[0][n],r2[1][n]
def cmp(p,q):
    """-1,0,1 for two tapes of one stable cone; None if the row orders do not meet"""
    if p==q: return 0
    n=0
    while n<min(len(p[0]),len(q[0])) and p[0][n]==q[0][n] and p[1][n]==q[1][n]: n+=1
    if n==len(p[0]): return -1
    if n==len(q[0]): return 1
    pre=(p[0][:n],p[1][:n]); a=(p[0][n],p[1][n]); b=(q[0][n],q[1][n])
    for x,y,v in((a,b,1),(b,a,-1)):
        k=0
        while x is not None and k<2000:
            if x==y: return v
            x=nextrow(pre,*x);k+=1
    return None
def sh(p,k=3): return ' '.join('('+','.join(map(str,r))+')'+('' if (len(r)%2 or len(r)==4 or l==len(r)//2) else '/%d'%l) for r,l in zip(p[0][k:],p[1][k:])) if p[0][:3]==S[0] else B.show(p)
# --- two-row (N-row) matrices, BM4
def parents(A):
    N=len(A[0]);par=[[-1]*len(A) for _ in range(N)]
    for m in range(N):
        for i in range(len(A)):
            j=i
            while True:
                j=(j-1 if m==0 else par[m-1][j]) if j>=0 else -1
                if j<0 or A[j][m]<A[i][m]: break
            par[m][i]=j
    return par
def expand(A,n):
    par=parents(A);c=len(A)-1;N=len(A[0])
    ms=[m for m in range(N) if par[m][c]>=0]
    if not ms: return A[:-1]
    m0=max(ms);r=par[m0][c]
    def anc(m,d):
        while d>r: d=par[m][d]
        return d==r
    out=list(A[:c])
    for i in range(1,n+1):
        for d in range(r,c):
            out.append(tuple(A[d][m]+(i*(A[c][m]-A[r][m]) if m<m0 and anc(m,d) else 0) for m in range(N)))
    return tuple(out)
def standard(N,L,nn=3):
    seen=set();st=[tuple((k,)*N for k in range(L+1))]
    while st:
        A=st.pop()
        if A in seen or not A: continue
        seen.add(A)
        for n in range(nn+1):
            X=expand(A,n)
            for k in range(len(X),0,-1):
                Y=X[:k]
                if len(Y)<=L+1: st.append(Y);break
    return sorted(A for A in seen if len(A)<=L)
def ms(A): return ''.join('(%s)'%','.join(map(str,c)) for c in A)
