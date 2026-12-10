"""Exact check of an interpretation given as rational matrices: weak orientation of all 11
rules entrywise, first entries >= 1, upper triangularity, and the (0,last) gaps."""
from fractions import Fraction as Fr
RULES = [('fR','fR','R')]
RULES = [('fR','fR','R'),('tR','tR','2R'),('f0','f0','0f'),('f1','f1','0t'),('f2','f2','1f'),
         ('t0','t0','1t'),('t1','t1','2f'),('t2','t2','2t'),('l0','L0','Lt'),('l1','L1','Lff'),('l2','L2','Lft')]
def mul(A,B):
    n=len(A); return [[sum(A[i][k]*B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
def ev(M,w):
    P=M[w[0]]
    for c in w[1:]: P=mul(P,M[c])
    return P
def check(M):
    n=len(M['f']); ok=True
    for s,A in M.items():
        assert A[n-1]==[Fr(1) if j==n-1 else Fr(0) for j in range(n)], s
        assert all(A[i][j]>=0 for i in range(n) for j in range(n)), s
        assert A[0][0]>=1, s
        ut = all(A[i][j]==0 for i in range(n) for j in range(i))
        if not ut: print('not UT', s)
    gaps={}
    for name,l,r in RULES:
        L,R=ev(M,l),ev(M,r)
        for i in range(n):
            for j in range(n):
                if L[i][j]<R[i][j]: ok=False; print('violated',name,i,j,L[i][j],R[i][j])
        gaps[name]=L[0][n-1]-R[0][n-1]
    return ok,gaps
def value(M,w):
    P=ev(M,'L'+w+'R'); return P[0][len(P)-1]
if __name__=='__main__':
    F=Fr
    I3=lambda a,b,c:[[F(a),F(0),F(0)],[F(0),F(b),F(0)],[F(0),F(0),F(1)]]
    E=[[F(1),F(1),F(0)],[F(0),F(0),F(0)],[F(0),F(0),F(1)]]
    M={'0':I3(1,3,1),'1':E,'2':E,'t':E,'f':I3(1,1,1),
       'L':[[F(1),F(1),F(1,2)],[F(0),F(0),F(0)],[F(0),F(0),F(1)]],
       'R':[[F(1),F(0),F(0)],[F(0),F(3),F(3)],[F(0),F(0),F(1)]]}
    ok,g=check(M); print('weakly orients:',ok,'gaps',g)
    for w in ['f','t','ft','tf','fff','tff','fft']: print(w,value(M,w))
