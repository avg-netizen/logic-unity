# counts from the recursion over (g,n): weights b(g)+n, in the order of the cut points
import sys
K=int(sys.argv[1])
def mset(l,K):  # number of multisets by weight, l[j]=number of kinds of weight j
    A=[1]+[0]*K
    for j in range(1,K+1):
        for _ in range(0):pass
    s=[0]*(K+1)
    for d in range(1,K+1):
        for m in range(d,K+1,d): s[m]+=d*l[d]
    for n in range(1,K+1): A[n]=sum(s[i]*A[n-i] for i in range(1,n+1))//n
    return A
def notes(K):  # exponents f<ω^ω as tuples of coefficients (high first), weight 3+sum (i+2)c_i <= K
    out=[]
    D=K
    def go(i,left,cur):
        if i<0: out.append((tuple(cur),K-left)); return
        for c in range(0,left//(i+2)+1): go(i-1,left-c*(i+2),cur+[c])
    if K>=3: go(D,K-3,[])
    out.sort(); return [w for _,w in out]
def counts(bs,K):
    l=[0]*(K+1)
    for b in bs:
        n=0
        while b+n<=K:
            A=mset(l,K)
            for j in range(b+n,K+1): l[j]+=A[j-b-n]
            n+=1
    A=mset(l,K)          # exponents t by |pTape t|
    i=[0]+A[:K]
    return l,A,mset(i,K)
l,A,f=counts([1],K); print('below e0   l',l[1:]);print('  A',A);print('  c(2..)',f)
l,A,g=counts([1]+notes(K),K); print('below e_(w^w) c',g)
print([round(f[i+1]/f[i],3) for i in range(K-4,K)],[round(g[i+1]/g[i],3) for i in range(K-4,K)])
