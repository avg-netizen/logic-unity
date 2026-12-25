# e_n(k) = largest m with [n]_m * 2^k = 0 in A_m, i.e. period of row n in A_m divides 2^k
def table_rows(m, want):
    N=1<<m
    # rows computed downward, each stored as list of one period (increasing, last = N)
    P=[None]*(N+1); P[N]=None
    def val(a,b):
        if a==N: return (b-1)%N+1
        r=P[a]; return r[(b-1)%len(r)]
    for a in range(N-1,0,-1):
        r=[a+1]
        while r[-1]!=N: r.append(val(r[-1],a+1))
        P[a]=r
    return {n:(1 if (n%N==0) else len(P[n%N])) for n in want}
M=13; want=range(1,13); per={m:table_rows(m,want) for m in range(1,M+1)}
for n in want:
    out=[]
    for k in range(0,5):
        ms=[m for m in range(1,M+1) if per[m][n] > (1<<k)]
        # zero of A_m has 'period' 2^m in Dougherty-Jech; row n%N==0 acts as identity
        ms=[m for m in range(1,M+1) if ((1<<k)%(1<<m)!=0 if n%(1<<m)==0 else (1<<k)%per[m][n]!=0)]
        out.append(min(ms)-1 if ms else '>=%d'%M)
    print(n,out)
