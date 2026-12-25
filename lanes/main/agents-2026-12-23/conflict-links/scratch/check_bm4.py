"""conflict-links, link 2: Reference.lean of BMS-Well-Ordering-Lean (as used by apgoucher/z2_eq_bm4, fd800ecc) written over
literally, against PatMat.expand (RoadPatMatDef) written over literally. Three rows, all matrices reached from the chains."""
def gb(b,p):
    for x in range(b-1,-1,-1):
        if p(x): return x
    return None
def chain(f,c,fuel):
    out=[]
    while fuel>0:
        n=f(c)
        if n is None: break
        out.append(n); c=n; fuel-=1
    return out
def parent(row,A,t):
    if t>=len(A): return None
    if row==0: return gb(t,lambda c:A[c][0]<A[t][0])
    L=set(chain(lambda x:parent(row-1,A,x),t,t))
    return gb(t,lambda c:c in L and A[c][row]<A[t][row])
def their(A,n):
    if not A: return A
    l=len(A)-1; m=gb(len(A[l]),lambda r:parent(r,A,l) is not None)
    if m is None: R=A[:l]
    else:
        p=parent(m,A,l); R=list(A[:p]); B=A[p:l]; first=B[0]; last=A[l]
        for k in range(n+1):
            for j,col in enumerate(B):
                R.append(tuple(v+k*(last[r]-first[r]) if r<m and (j==0 or p in chain(lambda x:parent(r,A,x),p+j,p+j)) else v for r,v in enumerate(col)))
    h=max([max([i+1 for i,v in enumerate(c) if v]+[0]) for c in R]+[0])
    return tuple(c[:h] for c in R)
def Anc(a,k,i,j):
    if k==0: return i<j
    return Anc(a,k-1,i,j) and a[i][k-1]<a[j][k-1] and all(a[i][k-1]<a[x][k-1] for x in range(i+1,j) if Anc(a,k-1,x,j))
def Par(a,m,i,j): return Anc(a,m,i,j) and a[i][m]<a[j][m] and all(a[j][m]<=a[x][m] for x in range(i+1,j) if Anc(a,m,x,j))
def ours(A,n):
    if not A: return A
    N=len(A[0]); L=len(A)-1; root=None
    for m in range(N-1,-1,-1):
        c=[i for i in range(L) if Par(A,m,i,L)]
        if c: root=(m,c[0]); break
    if root is None: return A[:-1]
    m0,r=root; out=[]
    for p in range(r+(n+1)*(L-r)):
        if p<r: out.append(A[p]); continue
        q,j=divmod(p-r,L-r)
        out.append(tuple(A[r+j][m]+(q*(A[L][m]-A[r][m]) if m<m0 and (j==0 or Anc(A,m+1,r,r+j)) else 0) for m in range(N)))
    return tuple(out)
def trim(A):
    h=max([max([i+1 for i,v in enumerate(c) if v]+[0]) for c in A]+[0]); return tuple(c[:h] for c in A)
N=3; seen=set(); todo=[tuple((i,)*N for i in range(q)) for q in range(1,6)]; cmp=0
while todo:
    M=todo.pop()
    if not M or M in seen: continue
    seen.add(M)
    for n in range(3):
        E=ours(M,n); assert trim(E)==their(trim(M),n),(M,n); cmp+=1
        if len(E)<=7: todo.append(E)
print('three rows, at most 7 columns:',len(seen),'matrices,',cmp,'expansions, equal after removal of zero rows; injective:',len({trim(M) for M in seen})==len(seen))
for t in range(6): assert their(((0,)*4,(1,)*4),t)==trim(tuple((i,)*3 for i in range(t+1)))
print('(0000)(1111)[t] = (000)(111)...(ttt) for t <= 5')
