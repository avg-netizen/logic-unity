# Laver table A_n (numpy); names below n; word a acts on name i: v2(a * 2^i), n = "at least n"
import numpy as np, itertools, sys
n=int(sys.argv[1]); N=2**n
T=np.zeros((N+1,N+1),dtype=np.int32)
T[N,1:]=np.arange(1,N+1)
for a in range(N-1,0,-1):
    T[a,1]=a+1
    x=a+1
    # a*(b+1)=(a*b)*(a+1)
    for b in range(1,N):
        x=T[x,a+1]; T[a,b+1]=x
def v2(x):
    return (x & -x).bit_length()-1
crit=[None]+[v2(a) for a in range(1,N+1)]
act=[None]+[[v2(int(T[a,2**i])) for i in range(n)]+[n] for a in range(1,N+1)]
print("j on names",act[1])
# triples a->b->c, c<n
def rows(L):  # all rows of length L, step 1, entries < n, with crit first
    S=set()
    for a in range(1,N+1):
        c=crit[a]
        r=[c]
        for _ in range(L-1): 
            r.append(act[a][r[-1]] if r[-1]<n else n)
        if r[-1]<n: S.add(tuple(r))
    return S
for L in (3,4):
    S=rows(L); J=act[1]
    print(L,len(S),sorted(S)[:30])
    im=[ (s,tuple(J[i] for i in s)) for s in itertools.combinations(range(n),L)]
    bad=[(s,t) for s,t in im if t[-1]<n and (t in S)!=(s in S)]
    print(" differ:",len(bad),bad[:15])
np.save('/tmp/claude-1002/s/862958720427/scratchpad/T%d.npy'%n,T)
