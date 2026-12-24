# Control for the paper proof of part b. Worlds: X = {0..N-1}, beta a nonincreasing list of exponents given by its equalities and by the sizes of the gaps
# between its exponents (from below to above). Names: nonincreasing lists with at most Lm terms. Types of m-tuples: the table of the least closed set
# around the points, with their places. For each type that occurs: its least tuple. Compared: the order (place by place) of the least tuples of two types.
import itertools,sys
def world(eq,gaps):
    # eq: multiplicities of the distinct exponents of beta, from the largest down; gaps: sizes from the lowest gap to the top gap
    ks=len(eq); assert len(gaps)==ks+1
    pos=[];x=0
    for j in range(ks): x+=gaps[j]; pos.append(x); x+=1
    N=x+gaps[ks]; B=[]
    for m,p in zip(eq,reversed(pos)): B+=[p]*m
    return N,tuple(B)
def add(x,z): return z if not x else (tuple(e for e in x if not z or e>=z[0])+z)
def names(N,Lm): return [t for k in range(Lm+1) for t in itertools.combinations_with_replacement(range(N-1,-1,-1),k)]
def pre(B,y):  # z with B+z=y or None
    for k in range(len(B)+1):
        z=y[k:]
        if y[:k]==B[:k] and add(B,z)==y: return z
    return None
def diff(x,y):
    k=0
    while k<len(x) and k<len(y) and x[k]==y[k]: k+=1
    return y[k:]
def hull(B,pts):
    S={()}; st=list(pts)
    while st:
        y=st.pop()
        if y in S: continue
        S.add(y)
        for k in range(len(y)): st.append(y[:k])
        z=pre(B,y)
        if z is not None: st.append(z)
    if pre(B,()) is not None: pass
    return sorted(S)
def typ(B,pts,cache={}):
    key=(B,frozenset(pts)); H=cache.get(key)
    if H is None:
        S=hull(B,pts); n=len(S)
        d=[[diff(S[p],S[q]) for q in range(n)] for p in range(n)]
        F=[('z',p) for p in range(n) if not S[p]]
        le=[(p,q) for p in range(n) for q in range(p,n)]
        F+=[('e',a,b) for a in le for b in le if d[a[0]][a[1]]<=d[b[0]][b[1]]]
        F+=[('t',p,q) for p in range(n) for q in range(p+1,n) if len(d[p][q])==1]
        F+=[('m',p,q) for p in range(n) for q in range(n) if add(B,S[p])==S[q]]
        F+=[('v',q) for q in range(n) if pre(B,S[q]) is not None]
        H=({x:i for i,x in enumerate(S)},(n,tuple(F))); cache[key]=H
    return (H[1],tuple(H[0][x] for x in pts))
def least(eq,gaps,m,Lm):
    N,B=world(eq,gaps); L={}
    for s in itertools.product(names(N,Lm),repeat=m):
        t=typ(B,s); L[t]=s if t not in L else tuple(min(a,b) for a,b in zip(L[t],s))
    for t,s in L.items(): assert typ(B,s)==t,('no least tuple',eq,gaps,t)
    return L
le=lambda s,u: all(a<=b for a,b in zip(s,u))
def cmp(eq,g,h,m,Lm):
    P=least(eq,g,m,Lm); Q=least(eq,h,m,Lm); C=[t for t in P if t in Q]
    bad=[(P[t],P[u],Q[t],Q[u]) for t in C for u in C if le(P[t],P[u])!=le(Q[t],Q[u])]
    return len(P),len(Q),len(C),bad
if __name__=='__main__':
    for m,Lm,K in [(1,3,3),(2,2,4)]:
        for eq in [(1,),(2,),(1,1)]:
            low=len(eq); fin=[0,1,2] if m==1 else [0,1]
            for lows in itertools.product(fin+['inf'],repeat=low):
                g=[K if x=='inf' else x for x in lows]; h=[K+1 if x=='inf' else x for x in lows]
                if sum(g)>5 and m==2: continue
                for tg,th in [(K,K+1),(0,2),(1,3)]:
                    if m==2 and sum(h)+th>8: continue
                    a,b,c,bad=cmp(eq,g+[tg],h+[th],m,Lm)
                    same=(tg==K)
                    if same and not (a==b==c): print('OCC DIFFERENT',m,eq,g+[tg],h+[th],a,b,c)
                    if bad: print('BAD',m,eq,g+[tg],h+[th],bad[0])
                    print(m,eq,lows,'top',tg,th,'types',a,b,'common',c,'order different',len(bad),flush=True)
    # sharpness: a lower gap of a different size, or other equalities
    def clash(P,Q):   # t1 only in P, t2 in both, least(t1) < least(t2) in P: no common list for {t1,t2}
        for t in P:
            if t not in Q:
                for u in P:
                    if u in Q and le(P[t],P[u]) and P[t]!=P[u]: return P[t],P[u]
    print('different lower gap',clash(least((1,),[1,2],1,2),least((1,),[0,2],1,2)),clash(least((1,1),[1,1,1],2,2),least((1,1),[1,0,1],2,2)))
    print('different equalities',clash(least((1,),[1,2],1,2),least((2,),[1,2],1,2)))
