# Independent small check (own Laver table code): which M occur as last number for base 0,1,2,M and stem 0,1,2,4,M; word with crit 0
import sys
def table(n):
    N=1<<n; T=[None]*(N+1)
    T[N]=list(range(N+1))
    for a in range(N-1,0,-1):
        r=[0]*(N+1); r[1]=a+1
        for b in range(1,N): r[b+1]=T[r[b]][a+1]
        T[a]=r
    return T
v=lambda x:(x&-x).bit_length()-1
n=int(sys.argv[1]); N=1<<n; T=table(n)
# element a acts on name i<n: i -> v(T[a][2^i]); its critical number is v(a)
def ok(row,step):
    return any(v(a)==row[0] and all(v(T[a][1<<row[i]])==row[i+step] for i in range(len(row)-step)) for a in range(1,N))
print("n",n,"base last:",[M for M in range(3,n) if ok([0,1,2],1) and ok([0,1,2,M],1)])
print("stem last:",[M for M in range(5,n) if ok([0,1,2,4,M],2)])
