# cw.py COST POINTS COMPONENTS: independent control for N = 2, below Gamma_0, by the tracking chains of Carlson and Wilken (Wilken 2021, Definitions 3.61, 3.62, 3.69, 3.82, Theorem 4.2).
# No covering rule is used. Ordinals below Gamma_0: tuples of terms (a,b) = phi(a,b), weakly decreasing. All chains with indices from a finite set are listed,
# sorted by <_TC, their <=_1- and <=_2-predecessors are read off Theorem 4.2; then the least top of a covering inside this finite structure is computed for each pattern.
import sys, functools
sys.setrecursionlimit(10000)
Z=(); ONE=((Z,Z),); W=((Z,ONE),)
@functools.lru_cache(None)
def cp(x,y): # principal terms
    if x==y: return 0
    (a,b),(c,d)=x,y; k=cm(a,c)
    if k==0: return cm(b,d)
    if k<0: r=cm(b,(y,)); return -1 if r<0 else (1 if r>0 else 0)
    return -cp(y,x)
@functools.lru_cache(None)
def cm(x,y):
    for u,v in zip(x,y):
        k=cp(u,v)
        if k: return k
    return (len(x)>len(y))-(len(x)<len(y))
def add(x,y):
    if not y: return x
    return tuple(u for u in x if cp(u,y[0])>=0)+y
def sub(x,y): # -x + y, x <= y
    i=0
    while i<len(x) and i<len(y) and x[i]==y[i]: i+=1
    return y[i:]
def phi(a,b): # value of phi(a,b) as an ordinal
    if len(b)==1 and cm(b[0][0],a)>0 : return b
    if len(a)==1 and not b and cp((a,b),a[0])==0: return a
    return ((a,b),)
def isE(p): return p[0]!=Z
def lg(p): return (p,) if isE(p) else p[1]     # logarithm of a principal term
def end(x): return x[-1]
def mul(t,x): # t * x for an epsilon number t (principal term)
    r=Z
    for p in x: r=add(r,phi(Z,add((t,),lg(p))))
    return r
def mu(t): return phi(Z,t[0])                   # omega^(level)
def zeta(t): return lg(t[1][-1]) if t[1] else Z
def lam(t): return add(mul(t,t[0]),zeta(t))
def name(x):
    if not x: return '0'
    o=[]; i=0
    while i<len(x):
        j=i
        while j<len(x) and x[j]==x[i]: j+=1
        a,b=x[i]; n=j-i
        o.append(str(n) if x[i]==ONE[0] else (('w' if b==ONE else 'w^(%s)'%name(b)) if a==Z else ('e(%s)'%name(b) if a==ONE else 'phi(%s,%s)'%(name(a),name(b))))+('.%d'%n if n>1 else '')); i=j
    return '+'.join(o)
def unit(c,i): # index l of the unit of component i, or -1
    t=end(c[i][0])
    for l in range(i-1,-1,-1):
        if len(c[l])==2 and cp(end(c[l][0]),t)<=0: return l
    return -1
def rho(c):
    n=len(c)-1; t=end(c[n][0])
    if len(c[n])==1:
        l=unit(c,n); return add(sub((end(c[l][0]),),lg(t)) if l>=0 else lg(t),ONE)
    s=c[n][1]
    if cm((end(s),),mu(t))<0: return add(mul(t,lg(end(s))),(t,))
    return add(lam(t),ONE)
def less(x,y): # Definition 3.82
    i=j=0; n,l=len(x),len(y)
    i=0
    while i<min(n,l) and x[i]==y[i]: i+=1
    if i==min(n,l): return n<l
    a,b=x[i],y[i]
    if a[0]!=b[0]: return cm(a[0],b[0])<0
    if len(a)==2 and len(b)==2: return cm(a[1],b[1])<0
    if len(a)==1: return i==n-1 or cm(x[i+1][0],(end(b[0]),))<0
    return not (i==l-1 or cm(y[i+1][0],(end(a[0]),))<0)
@functools.lru_cache(None)
def prin(k,ctx): # principal terms of cost exactly k; an epsilon number of the context costs 1
    out=set()
    if k==1: out|={ONE[0]}|set(ctx)
    for a in range(0,k):
        for x in ords(a,ctx):
            for y in ords(k-1-a,ctx):
                if not x and not y: continue
                t=phi(x,y)
                if len(t)==1 and t==((x,y),) and t[0] not in ctx and lt0(t[0],x,y): out.add(t[0])
    return tuple(out)
def lt0(t,x,y): return cm(x,(t,))<0 and cm(y,(t,))<0
@functools.lru_cache(None)
def ords(k,ctx): # ordinals of cost exactly k
    if k<0: return ()
    if k==0: return (Z,)
    out=set(prinw(k,ctx))
    for m in range(1,k):
        for x in ords(m,ctx):
            if x:
                for p in prinw(k-m,ctx):
                    if cp(x[-1],p[0])>=0: out.add(x+p)
    return tuple(out)
@functools.lru_cache(None)
def prinw(k,ctx): return tuple((p,) for p in prin(k,ctx))
def build(F,C,mx,cap): # chains with first index F, cost of the other indices at most C
    out=[]; cur=[(((F,),),0,frozenset())]
    while cur:
        nx=[]
        for c,k,cx in cur:
            out.append(c); n=len(c)-1; t=end(c[n][0]); l=unit(c,n); new=l<0 or cp(end(c[l][0]),t)<0; cy=cx|{t} if isE(t) else cx
            if len(c[n])==1 and isE(t) and new:
                m=mu(t)
                for d in range(1,C-k+1):
                    for s in ords(d,cy):
                        if cm(s,m)<=0: nx.append((c[:-1]+((c[n][0],s),),k+d,cy))
            if len(c)<mx:
                r=rho(c); bad=(t,) if len(c[n])==1 and isE(t) and new else None
                for d in range(1,C-k+1):
                    for a in ords(d,cy):
                        if cm(a,r)<0 and a!=bad: nx.append((c+((a,),),k+d,cy))
        if len(out)+len(nx)>cap: return None
        cur=nx
    return out
def pred(c,ix,by): # sets of proper <=_1- and <=_2-predecessors inside the list
    p1=set(); p2=set()
    for i in range(len(c)):
        if len(c[i])==2:
            for s,v in by[c[:i]+((c[i][0],),)]:
                if cm(s,c[i][1])<0: p1.add(v)
        if i<len(c)-1 and c[:i+1] in ix: p1.add(ix[c[:i+1]])
    i=len(c)-1
    while True:
        l=unit(c,i)
        if l<0: break
        if c[:l+1] in ix: p2.add(ix[c[:l+1]])
        i=l
    return p1,p2
def num(n): return ONE*n
def patterns(n,N=2):
    # all patterns with n points: per row a set of pairs, laws: transitive, respect, row m+1 inside row m
    if n==1: return [(1,frozenset(),frozenset())]
    out=[]
    for (k,r1,r2) in patterns(n-1):
        j=n-1
        def ch(par,prev):
            return par
        A1=[None]+list(range(j))
        for p in A1:
            a1=set() if p is None else {p}|{i for i in range(j) if (i,p) in r1}
            if any((x,j-0) and (x<y<j) and not (x,y) in r1 for x in a1 for y in range(x+1,j)): continue
            for q in [None]+sorted(a1):
                a2=set() if q is None else {q}|{i for i in range(j) if (i,q) in r2}
                if any((y in a1) and not (x,y) in r2 for x in a2 for y in range(x+1,j)): continue
                out.append((n,r1|{(x,j) for x in a1},r2|{(x,j) for x in a2}))
    return out
def mat(P):
    n,r1,r2=P; f=lambda r,j: 1+max((f(r,i) for i in range(j) if (i,j) in r),default=-1)
    return ''.join('(%d,%d)'%(f(r1,j),f(r2,j)) for j in range(n))
def least(P,p1,p2,succ,M):
    # left to right; state: positions of the points that still have a relation to a later point; value: least last position
    n,r1,r2=P; st={():-1}; op=[]
    for j in range(n):
        new=[i for i in op+[j] if any((i,k) in r1 for k in range(j+1,n))]; nx={}
        need=[(op.index(i),(i,j) in r2) for i in op if (i,j) in r1]
        for s,last in st.items():
            if need:
                k,_=max(need); cand=[v for v in succ[s[k]] if v>last and all((s[q] in p2[v]) if t else (s[q] in p1[v]) for q,t in need)]
            else: cand=range(last+1,M)
            if j not in new and cand: cand=[min(cand)]
            for v in cand:
                d=dict(zip(op,s)); d[j]=v; key=tuple(d[i] for i in new)
                if nx.get(key,M)>v: nx[key]=v
        st=nx; op=new
        if not st: return None
    return min(st.values())
def cname(c): return '('+', '.join('('+', '.join(name(x) for x in a)+')' for a in c)+')'
def struct(F,C,mx):
    L=None # a list cut at cost C gives upper bounds only; the cost used is printed
    while L is None and C>0: L=build(F,C,mx,CAP); C-=1
    L=sorted(L,key=functools.cmp_to_key(lambda x,y: -1 if less(x,y) else (0 if x==y else 1)))
    assert all(less(L[i],L[i+1]) and not less(L[i+1],L[i]) for i in range(len(L)-1))
    ix={c:i for i,c in enumerate(L)}; M=len(L); p1=[];p2=[]; by={}
    for c in L:
        h=c if len(c[-1])==1 else c[:-1]+((c[-1][0],),); by.setdefault(h,[]).append((Z if len(c[-1])==1 else c[-1][1],ix[c]))
    for c in L:
        a,b=pred(c,ix,by); assert b<=a; p1.append(a); p2.append(b)
    for i in range(M): # laws of patterns inside the list
        assert max(p1[i],default=-1)<i
        for a in p1[i]: assert p1[a]<=p1[i]
        for a in p2[i]: assert p2[a]<=p2[i] and all((a in p2[b]) for b in p1[i] if b>a)
    succ=[[] for _ in L]
    for i in range(M):
        for a in p1[i]: succ[a].append(i)
    return L,p1,p2,succ,C+1
if __name__=='__main__':
    # cw.py KF C N CAP: first indices of cost <= KF, other indices of total cost <= C, patterns with one root and at most N points
    KF,C,NN,CAP=map(int,sys.argv[1:5]); Fs=sorted({(p,) for k in range(1,KF+1) for p in prin(k,frozenset())},key=functools.cmp_to_key(cm))
    todo=[P for n in range(1,NN+1) for P in patterns(n) if all((0,j) in P[1] for j in range(1,n)) and not any((a,b) in P[2] and (b,c) in P[1] and (a,c) in P[2] for a in range(n) for b in range(n) for c in range(n))]
    print('first indices',len(Fs),'patterns',len(todo),flush=True); seen=0
    for f,F in enumerate(Fs):
        for g in (cp,cm,prin,ords,prinw): g.cache_clear()
        L,p1,p2,succ,c=struct(F,C,NN); rest=[]
        for P in todo:
            v=least(P,p1,p2,succ,len(L))
            if v is None: rest.append(P)
            else: print(mat(P),f,v,cname(L[v]),flush=True)
        todo=rest; print('#',name(F),'chains',len(L),'cost',c,'left',len(todo),flush=True)
