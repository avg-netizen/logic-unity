"""Matrix facts for additive-general/NOTE.md: check_rows.py of additive-rows (lane B), now with 4 and 5 rows; from-G relations with every row >= 2 go to a 2-ancestor of r;
CH: r of an earlier copy is a j-ancestor of every column of a later copy that is r or has r as a j-ancestor, j < m."""
import sys, itertools, random
def anc(M):
    N=len(M[0]); L=len(M); A=[[set() for _ in M] for _ in range(N)]; P=[[None]*L for _ in range(N)]
    for k in range(N):
        for j in range(L):
            cand=range(j) if k==0 else sorted(A[k-1][j])
            for i in reversed(list(cand)):
                if M[i][k]<M[j][k]: P[k][j]=i; A[k][j]={i}|A[k][i]; break
    return A,P
def expand(M,n):
    A,P=anc(M); N=len(M[0]); c=len(M)-1
    ms=[k for k in range(N) if P[k][c] is not None]
    if not ms: return M[:-1],None
    m=max(ms); r=P[m][c]; out=list(M[:c])
    for i in range(1,n+1):
        for j in range(r,c):
            out.append(tuple(M[j][k]+(i*(M[c][k]-M[r][k]) if k<m and (j==r or r in A[k][j]) else 0) for k in range(N)))
    return tuple(out),(m,r)
def check(M,n):
    E,info=expand(M,n)
    if info is None: return
    m,r=info; c=len(M)-1; l=c-r; A,_=anc(M); D,_=anc(E); N=len(M[0])
    des=lambda k,j: j==r or r in A[k][j]
    for j in range(r+1,c): assert r in A[0][j],('F1',M)
    for j in range(r,c):
        for k in range(N):
            for g in A[k][j]:
                if g<r and j>r:
                    assert g in A[0][r],('F2',M)
                    if k>=1: assert g in A[1][r],('F3',M)
    for g in A[0][r]: assert g in A[0][c],('F4',M)
    for J in range(len(E)):
        bj,j=(0,J) if J<r else ((J-r)//l, r+(J-r)%l)
        for k in range(N):
            for I in D[k][J]:
                bi,i=(0,I) if I<r else ((I-r)//l, r+(I-r)%l)
                if I<r or bi==bj: assert i in A[k][j],('C1',M,I,J,k)
                else: assert k<m and i in A[k][c] and des(k,j),('C2',M,I,J,k)
    for J in range(len(E)):
        if J<c: continue
        bj,j=(J-r)//l, r+(J-r)%l
        for k in range(m):
            if des(k,j):
                for b in range(bj): assert r+b*l in D[k][J],('CH',M,J,k,b)
def run(N,maxlen,depth):
    seen=set(); todo=[tuple((i,)*N for i in range(q)) for q in range(2,6)]
    while todo:
        M=todo.pop()
        if M in seen or not M: continue
        seen.add(M); 
        for n in range(0,4):
            E,_=expand(M,n)
            if E and len(E)<=maxlen and E not in seen: todo.append(E)
    for M in seen:
        for n in (1,2,3): check(M,n)
    return len(seen)
import time
for N,L in ((3,7),(4,6),(4,7),(5,6)):
    t0=time.time(); print('standard, rows',N,'length <=',L,':',run(N,L,0),'matrices, ok', round(time.time()-t0),'s',flush=True)
random.seed(1); t=0; big={}
for N in (4,5):
    for _ in range(80000):
        L=random.randint(2,8); M=tuple(tuple(sorted((random.randint(0,4) for _ in range(N)),reverse=True)) for _ in range(L)); check(M,2); t+=1
        i=expand(M,1)[1]; big[(N,i and i[0]+1)]=big.get((N,i and i[0]+1),0)+1
print('random matrices, standard or not:',t,'ok; (rows, row of the bad root counted from 1):',sorted(big.items(),key=str))
