# tables.py: the claims that the two memos of 23 December call "Python check" (memo 2, claims 10 and 11; memo 1, point 10)
def table(N):
    n=2**N; T=[None]*(n+1); T[n]=list(range(n+1))
    for a in range(n-1,0,-1):
        r=[0,a+1]
        while r[-1]!=n: r.append(T[r[-1]][a+1])
        p=len(r)-1; T[a]=[0]+[r[1+(b-1)%p] for b in range(1,n+1)]
    return T
def v2(x): return (x&-x).bit_length()-1
for N in range(7,12):
    T=table(N); n=2**N; u=[1]
    while len(u)<N+1: u.append(T[1][u[-1]])
    w=T[u[1]][T[u[1]][1]]
    print('A_%d'%N,'u =',u[:6],' w = u1(u1 j) =',w,' row of w on 2^k:',[v2(T[w][2**k]) for k in range(N+1)],
          ' step 0:',[v2(T[1][2**k]) for k in range(N+1)],' step 1:',[v2(T[u[1]][2**k]) for k in range(N+1)])
    if N in(8,9):
        for i in (0,2):
            S=set(u[i+1:])|{T[u[i]][c] for c in range(1,n+1)}
            if i>0: S|={x for x in ()}
            while True:
                M=S|{T[a][b] for a in S for b in S}
                if M==S: break
                S=M
            print('  i=%d: closure has %d elements'%(i,len(S)),sorted(S) if len(S)<40 else '',' hits f(m)=7:',[(f,m) for f in sorted(S) for m in range(N+1) if v2(T[f][2**m])==7])
