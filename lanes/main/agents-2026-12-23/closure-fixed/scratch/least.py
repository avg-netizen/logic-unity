# Points omega*k_0 < omega*k_1 < ... (k_0 = 0): all are limits, so each such set is closed under ClF.
# fine type: comparison of all differences (Easier). coarse type: only which partial maps between the points belong to a mover.
# Search for two sets of the same fine type with no set of the same coarse type below both.
import itertools,sys
def types(x):
    n=len(x); P=[(i,j) for i in range(n) for j in range(i+1,n)]
    d={p:x[p[1]]-x[p[0]] for p in P}
    fine=tuple((d[p]>d[q])-(d[p]<d[q]) for a,p in enumerate(P) for q in P[a+1:])
    coarse=tuple(d[p]<=d[q] for p in P for q in P if p!=q and p[0]<=q[0] and p[1]<=q[1])
    return fine,coarse
for n in range(3,8):
    M={3:12,4:14,5:14,6:14,7:13}[n]
    F={};C={}
    for c in itertools.combinations(range(1,M+1),n-1):
        x=(0,)+c; f,g=types(x); F.setdefault(f,[]).append(x); C.setdefault(g,[]).append(x)
    def noleast(D):
        r=[]
        for t,L in D.items():
            m=tuple(map(min,zip(*L)))
            if m not in L: r.append((m,L))
        return r
    a=noleast(F); b=noleast(C)
    print('points',n,'max',M,'fine types',len(F),'without least',len(a),'| coarse',len(C),'without least',len(b))
    # pairs of the same fine type with nothing coarse below both
    best=None
    for m,L in a:
        g=types(L[0])[1]; K=C[g]
        for x,y in itertools.combinations(L[:40],2):
            lo=tuple(map(min,x,y))
            if lo in (x,y): continue
            if not any(all(z[i]<=lo[i] for i in range(n)) for z in K):
                s=max(x[-1],y[-1])
                if best is None or s<best[0]: best=(s,x,y)
    print('   example',best); sys.stdout.flush()
    if best: break
