# Nested collapses (NOTE.md). Terms: levels 0..n-1. Level n-1: constructors of the top system (F: smaller argument first, or
# L: greater first) with arguments of level <= n-1. Level i < n-1: th_i(q), q any term of level <= i+1. Points: level 0.
# Order (section 1): lower level < higher level; on one level the collapse rule, supports of th_i(q) = the greatest parts of level <= i.
#   python3 nested.py upper n F|L N     values increase on small and random terms, and stay below the claimed size
#   python3 nested.py lower n F|L K     increasing map from ALL notations with <= K signs below the claimed size
#   python3 nested.py control n F|L K   the same with the map for the other top system: must fail
import sys, functools, itertools, random
sys.setrecursionlimit(100000)
# ---------- ordinals: falling tuples of (principal, mult); principal = ('w',e), ('O',i) = Omega_i (i>=1), ('E',i,Z) = the
# epsilon-number number Z of level i: Z a sum of terms >= Omega_{i+1}, below Omega_{i+2}. Interned as ints.
OL=[()]; OI={():0}; PL=[]; PI={}
def mkO(t):
    if t not in OI: OI[t]=len(OL); OL.append(t)
    return OI[t]
def mkP(t):
    if t not in PI: PI[t]=len(PL); PL.append(t)
    return PI[t]
Z=0; ONE=mkP(('w',Z))
def nat(n): return mkO(((ONE,n),)) if n else Z
def one(p): return mkO(((p,1),))
n1=nat(1)
def Om(i): return one(mkP(('O',i))) if i else Z
def EP(i,z): return one(mkP(('E',i,z)))
@functools.lru_cache(None)
def cmpP(p,q):
    if p==q: return 0
    a,b=PL[p],PL[q]
    if a[0]=='w' and b[0]=='w': return cmpO(a[1],b[1])
    if a[0]=='w': return -1 if cmpO(a[1],one(q))<0 else 1
    if b[0]=='w': return -cmpP(q,p)
    if a[1]!=b[1]: return -1 if a[1]<b[1] else 1
    if a[0]=='O': return -1
    if b[0]=='O': return 1
    return cmpO(a[2],b[2])
@functools.lru_cache(None)
def cmpO(x,y):
    if x==y: return 0
    for (p,m),(q,n) in zip(OL[x],OL[y]):
        c=cmpP(p,q)
        if c: return c
        if m!=n: return 1 if m>n else -1
    return (len(OL[x])>len(OL[y]))-(len(OL[x])<len(OL[y]))
def add(x,y):
    X,Y=OL[x],OL[y]
    if not Y: return x
    q,n=Y[0]; h=[]; e=0
    for p,m in X:
        c=cmpP(p,q)
        if c>0: h.append((p,m))
        elif c==0: e=m
    return mkO(tuple(h)+((q,n+e),)+Y[1:])
def om(e):
    t=OL[e]
    if len(t)==1 and t[0][1]==1 and PL[t[0][0]][0]!='w': return e
    return one(mkP(('w',e)))
def lg(p): return PL[p][1] if PL[p][0]=='w' else one(p)
def mul(x,y):
    if x==Z or y==Z: return Z
    X=OL[x]; e=lg(X[0][0]); out=Z
    for p,m in OL[y]:
        if p!=ONE: out=add(out,mkO(((OL[om(add(e,lg(p)))][0][0],m),)))
        else: out=add(out,mkO(((X[0][0],X[0][1]*m),)+X[1:]))
    return out
def lvP(p):
    a=PL[p]; return a[1] if a[0]!='w' else level(a[1])
def level(x): return lvP(OL[x][0][0]) if x else 0
def show(x):
    if x==Z: return "0"
    def s(p):
        a=PL[p]
        if a[0]=='O': return "O%d"%a[1]
        if a[0]=='E': return "e%d[%s]"%(a[1],show(a[2]))
        return "1" if a[1]==Z else "w" if a[1]==n1 else "w^(%s)"%show(a[1])
    return "+".join(str(m) if p==ONE else s(p)+("*%d"%m if m>1 else "") for p,m in OL[x])
def lsub(a,x):
    A,X=list(OL[a]),list(OL[x])
    while A and X and A[0]==X[0]: A.pop(0); X.pop(0)
    if A and X and A[0][0]==X[0][0]: X[0]=(X[0][0],X[0][1]-A[0][1])
    return mkO(tuple(X))
def nxt(i,Y,k):
    """least epsilon-number E_i(w^Y * zeta), zeta >= 1, above k"""
    base=Z; x=k
    if level(k)==i:
        while x!=Z:
            a=PL[OL[x][0][0]]
            if a[0]=='w': x=a[1]; continue
            if a[0]=='E' and a[1]==i: base=a[2]
            break
    keep=mkO(tuple((p,m) for p,m in OL[base] if cmpO(lg(p),Y)>=0))
    return EP(i,add(keep,om(Y)))
# ---------- the collapse
class Sys:
    def __init__(s,n,top): s.n=n; s.top=top; s.memo={}; s.vm={}; s.sm={}
    def lev(s,t): return 0 if t[0]=='at' else t[1]
    # terms: ('at',k); ('c',n-1,x,y) with x<y; ('th',i,q)
    def sup(s,t,i):
        """the greatest parts of level <= i, as a tuple"""
        if s.lev(t)<=i: return (t,)
        k=(t,i)
        if k not in s.sm:
            s.sm[k]=s.sup(t[2],i)+(s.sup(t[3],i) if t[0]=='c' else ())
        return s.sm[k]
    def args(s,t):   # supports of a collapsed term
        return (t[2],t[3]) if t[0]=='c' else s.sup(t[2],t[1])
    def cmp(s,p,q):
        if p==q: return 0
        a,b=s.lev(p),s.lev(q)
        if a!=b: return -1 if a<b else 1
        if p[0]=='at' and q[0]=='at': return -1 if p[1]<q[1] else 1
        if p[0]=='at': return -1
        if q[0]=='at': return 1
        r=s.memo.get((p,q))
        if r is None:
            if p[0]=='c':
                k=(p[2],p[3]),(q[2],q[3])
                if s.top=='L': k=tuple(x[::-1] for x in k)
                c=s.cmp(k[0][0],k[1][0]) or s.cmp(k[0][1],k[1][1])
            else: c=s.cmp(p[2],q[2])
            if c<0: r=-1 if all(s.cmp(x,q)<0 for x in s.args(p)) else 1
            else: r=1 if all(s.cmp(x,p)<0 for x in s.args(q)) else -1
            s.memo[p,q]=r; s.memo[q,p]=-r
        return r
    def val(s,t):
        if t[0]=='at': return nat(t[1])
        if t not in s.vm:
            if t[0]=='c':
                O=Om(t[1]); x,y=s.val(t[2]),s.val(t[3])
                if s.top=='F': v=mul(om(om(add(O,x))),add(y,n1))
                else: v=add(mul(add(O,y),add(O,y)),add(x,n1))
            else:
                i,q=t[1],t[2]; k=functools.reduce(lambda a,b:a if cmpO(a,b)>=0 else b,[s.val(x) for x in s.args(t)])
                v=om(add(Om(i),add(k,n1))) if s.lev(q)<=i else nxt(i,s.val(q),k)
            s.vm[t]=v
        return s.vm[t]
    def size(s):
        n=s.n
        if s.top=='F': z=Om(n); z=EP(n-1,z)          # next epsilon-number after Omega_{n-1}
        else: z=om(om(n1)) if n==1 else om(mul(Om(n-1),om(n1)))   # n-1 = 0: w ; else Omega_{n-1}^w
        if s.top=='L' and n==1: return om(n1)
        # z is the type over Omega_{n-1}; collapse down:  E_{i}(w^z)
        for i in range(n-2,-1,-1): z=EP(i,om(z))
        return z
    def small(s,G):
        """all terms with at most G symbols"""
        by={1:[('at',0),('at',1)]}
        for g in range(2,G+1):
            new=[]
            low=[t for h in range(1,g) for t in by[h]]
            for i in range(s.n-1): new+=[('th',i,q) for q in by[g-1] if s.lev(q)<=i+1]
            for a in range(1,g-1):
                for x in by[a]:
                    for y in by[g-1-a]:
                        if s.cmp(x,y)<0: new.append(('c',s.n-1,x,y))
            by[g]=new
        return [t for h in by for t in by[h]]
def upper(n,top,N):
    s=Sys(n,top); S=s.size(); G=3
    T=s.small(G)
    while True:
        T2=s.small(G+1)
        if len(T2)>N: break
        T=T2; G+=1
    rnd=random.Random(3); P=list(T)
    for _ in range(N):      # deeper terms
        r=rnd.random(); x,y=(rnd.choice(P) for _ in range(2))
        if n>1 and r<.5:
            i=rnd.randrange(n-1)
            if s.lev(x)<=i+1: P.append(('th',i,x))
        else:
            c=s.cmp(x,y)
            if c: P.append(('c',n-1,x,y) if c<0 else ('c',n-1,y,x))
        if len(repr(P[-1]))>2500: P.pop()
    out=[]
    for name,Q in (("all <= %d symbols"%G,T),("with random deeper ones",list(set(P)))):
        Q=sorted(Q,key=functools.cmp_to_key(s.cmp)); bad=[(a,b) for a,b in zip(Q,Q[1:]) if cmpO(s.val(a),s.val(b))>=0]
        big=[t for t in Q if s.lev(t)==0 and cmpO(s.val(t),S)>=0]
        print("n=%d top %s size %s | %s: %d terms, order wrong %d, too large %d"%(n,top,show(S),name,len(Q),len(bad),len(big)),bad[:1],big[:1])
# ---------- the map from notations to terms
class NoTerm(Exception): pass
class Emb:
    def __init__(e,s,kit=None): e.s=s; e.kit=kit or s.top; e.m={}; e.mb={}
    def c(e,x,y):
        if e.s.cmp(x,y)>=0: raise NoTerm("arguments not increasing")
        return ('c',e.s.n-1,x,y)
    def W(e,i):
        """the least term of level i >= 1"""
        if i==0: return ('at',0)
        return ('c',i,('at',0),('at',1)) if i==e.s.n-1 else ('th',i,('at',0))
    def pair(e,i,q,y):
        """increasing in y, then in q, for q below y; y of level i (at top level with F: q a point of lower level)"""
        if i==e.s.n-1:
            if e.kit=='L': return e.c(q,e.up(i,y,1))
            return e.c(q,e.c(e.W(i),e.up(i,y,1)))
        return ('th',i,e.poly(i+1,[y,q]))
    def up(e,i,t,k):
        for _ in range(k):
            if i==e.s.n-1: t=e.c(('at',0),t) if t!=('at',0) else ('at',1)
            else: t=('th',i,t)
        return t
    def poly(e,j,cs,extra=0):
        """a term of level j >= 1 for Omega_j^k*c_k + ... + c_0 with terms c of lower level; greater for greater k"""
        t=e.up(j,e.W(j),1)
        for _ in range(8*(len(cs)-1+extra)): t=e.pair(j,('at',0),t)
        for c in cs: t=e.pair(j,c,t)
        return t
    def e(e,i,Y):
        while i>0 and level(Y)<i: i-=1
        k=(i,Y)
        if k not in e.m: e.m[k]=e.e0(i,Y)
        return e.m[k]
    def e0(e,i,Y):
        if level(Y)==0 and (Y==Z or OL[Y][0][0]==ONE): return e.up(0,('at',1),(OL[Y][0][1] if Y!=Z else 0)+1)
        if i==e.s.n-1 and e.kit=='F': return e.eb(Y,None)
        g=lg(OL[Y][0][0]); j=lg(OL[g][0][0]); X=om(om(j)); A=e.prov(i,X,j)
        if X==Y: return A
        E=lg(OL[X][0][0]); z=Y; n=0; Xn=n1
        while z!=Z and cmpO(lg(OL[z][0][0]),E)>=0: z,_=divrem(z,X); n+=1
        for _ in range(n): Xn=mul(Xn,X)
        c,r=divrem(Y,Xn); t=A
        for _ in range(5*(n-1)): t=e.pair(i,('at',0),t)
        for q in (c,r): t=e.pair(i,e.up(min(i,e.lv(q)),e.e(i,q),2),t) if i==0 else e.pair(i,e.e(i,q),t)
        return t
    def lv(e,q): return level(q)
    def prov(e,i,X,j):
        a=PL[OL[X][0][0]]
        if a[0]=='O': return e.up(i,e.W(i),1)
        if i==e.s.n-1: raise NoTerm("no term for %s on the top level"%show(X))
        if a[0]=='w': return ('th',i,e.poly(i+1,[e.e(i,j),('at',0)],3))
        zz=OL[a[2]]; p,m=zz[-1]; Yk=lg(p); rest=mkO(zz[:-1]+(((p,m-1),) if m>1 else ()))
        q=e.e(i,EP(i,rest)) if rest!=Z else ('at',0)
        # greater than all codes used for pairs and for w^(w^j): shift by Omega^12
        O=Om(i+1); sh=n1
        for _ in range(12): sh=mul(sh,O)
        return ('th',i,e.pair(i+1,q,e.e(i+1,add(sh,Yk))))
    # top level with F: M(x)*(y+1), M(x) = w^(w^x)
    def eb(e,Y,B):
        if (Y,B) not in e.mb: e.mb[Y,B]=e.eb0(Y,B)
        return e.mb[Y,B]
    def eb0(e,Y,B):
        i=e.s.n-1
        if Y==Z: return B if B is not None else ('at',0)
        if level(Y)<i or (i==0 and OL[Y][0][0]==ONE):
            if i==0: return e.up(0,B or ('at',1),OL[Y][0][1])
            return e.c(e.e(i-1,Y),B)
        j=lg(OL[lg(OL[Y][0][0])][0][0]); X=om(om(j)); z,r=divrem(Y,X)
        lab=e.up(i,e.W(i),1) if PL[OL[X][0][0]][0]=='O' else e.up(i,e.e(i,j),2)
        self_=PL[OL[X][0][0]][0]=='O'
        if B is None and self_ and z==n1: B1=lab
        else:
            y=e.eb(lsub(nat(2) if B is None and self_ else n1,z),e.c(('at',0),B if B is not None else e.up(i,lab,2)))
            B1=e.c(lab,e.up(i,y,1))
        return e.eb(r,B1) if r!=Z else B1
def divrem(x,X):
    E=lg(OL[X][0][0]); q=[]; r=[]
    for p,m in OL[x]:
        g=lg(p)
        if cmpO(g,E)>=0: q.append((OL[om(lsub(E,g))][0][0],m))
        else: r.append((p,m))
    return mkO(tuple(q)),mkO(tuple(r))
# ---------- all notations with at most K signs
def atomsin(x,i,out):
    """arguments Z of the greatest parts E_i(Z) inside x"""
    for p,m in OL[x]:
        a=PL[p]
        if a[0]=='w': atomsin(a[1],i,out)
        elif a[0]=='E':
            if a[1]==i: out.append(a[2])
            elif a[1]>i: atomsin(a[2],i,out)
    return out
def notations(K,n,S):
    pr={}; by={0:[Z]}; seen={Z}
    for k in range(1,K+1):
        ps=set()
        for x in by[k-1]:
            w=om(x)
            if PL[OL[w][0][0]][0]=='w': ps.add(w)
            for i in range(n):
                if x!=Z and level(x)==i+1 and lvP(OL[x][-1][0])==i+1 and all(cmpO(z,x)<0 for z in atomsin(x,i,[])): ps.add(EP(i,x))
        if k==1: ps|={Om(i) for i in range(1,n+1)}
        pr[k]=ps-seen; new=set(pr[k])
        for a in range(1,k):
            for p in pr[a]:
                for y in by[k-a]:
                    if y!=Z and cmpP(OL[p][0][0],OL[y][0][0])>=0: new.add(add(p,y))
        by[k]=list(new-seen); seen|=new
    return sorted((x for x in seen if level(x)==0 and cmpO(x,S)<0),key=functools.cmp_to_key(cmpO))
def lower(n,top,K,kit=None):
    s=Sys(n,top); S=s.size(); e=Emb(s,kit); prev=None; bad=[]; no=[]
    N=notations(K,n,S)
    for x in N:
        try: t=e.e(0,x)
        except NoTerm as err: no.append((show(x),str(err))); continue
        if prev and s.cmp(prev[1],t)>=0: bad.append((show(prev[0]),show(x)))
        prev=(x,t)
    print("n=%d top %s size %s%s: notations %d, order wrong %d, no term %d"%(n,top,show(S)," CONTROL" if kit else "",len(N),len(bad),len(no)),bad[:2],no[:2])
if __name__=="__main__":
    mode,n,top,K=sys.argv[1],int(sys.argv[2]),sys.argv[3],int(sys.argv[4])
    if mode=="upper": upper(n,top,K)
    elif mode=="lower": lower(n,top,K)
    else: lower(n,top,K,"F" if top=="L" else "L")
