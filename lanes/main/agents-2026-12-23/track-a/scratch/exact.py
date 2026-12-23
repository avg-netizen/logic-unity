# Finite part of the question `Exact` for the initial model: rows of the Laver table A_N, marks n < N.
# J_i n = index of u_i applied to the n-th critical point; None means "at least N".
import sys
from array import array
def rows(N):
    M=1<<N; R=[None]*(M+1); R[M]=array('l',[M])
    def ap(a,b):
        if a==M: return b
        r=R[a]; return r[(b-1)%len(r)]
    for a in range(M-1,0,-1):
        r=[a+1]
        while r[-1]!=M: r.append(ap(r[-1],a+1))
        R[a]=array('l',r)
    return ap,M
N=int(sys.argv[1]); ap,M=rows(N)
def idx(v): return None if v==M else (v&-v).bit_length()-1
u=[1]
while u[-1]!=M and len(u)<12: u.append(ap(1,u[-1]))
J=[[idx(ap(w,1<<n)) for n in range(N)] for w in u]
for i,r in enumerate(J): print('J',i,u[i],r)
bad=0;chk=0
for i in range(len(J)-1):
    im={x for x in J[i] if x is not None}
    for n in range(N):
        a,b=J[i][n],J[i+1][n]
        if a is not None and a==b:
            chk+=1
            if n not in im: bad+=1; print('NO PREIMAGE',i,n)
print('supports',{n:[i for i in range(len(J)-1) if J[i][n]!=J[i+1][n]] for n in range(N)})
print('N',N,'pairs checked',chk,'without preimage',bad)
