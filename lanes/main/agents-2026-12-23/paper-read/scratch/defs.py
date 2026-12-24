# Definitions of finite-paper/PROOF.md, sections 2 to 5, 10.1, 12, programmed from the text alone.
import sys
from functools import lru_cache
sys.setrecursionlimit(100000)
mon=lambda a,b:max(a-b,0)
memo=lru_cache(maxsize=None)
# 2.1 notations: () is 0, (e,n,r)
O=(); ONE=((),1,())
@memo
def nc(a,b):
    if a==b: return 0
    if a==O: return -1
    if b==O: return 1
    return nc(a[0],b[0]) or (a[1]>b[1])-(a[1]<b[1]) or nc(a[2],b[2])
@memo
def nf(a): return a==O or (a[1]>=1 and nf(a[0]) and nf(a[2]) and (a[2]==O or nc(a[2][0],a[0])<0))
def ins(e,n,x):
    if x==O: return (e,n,O)
    g,m,r=x; c=nc(e,g)
    return x if c<0 else (e,n+m,r) if c==0 else (e,n,x)
def add(a,b): return b if a==O else ins(a[0],a[1],add(a[2],b))
def mul(a,f): return O if a==O else a if f==O else (add(a[0],f),1,O)
def om(e): return (e,1,O)
# 2.2 expressions: 'seed' or (n,p,q,c); sums: tuples of (o,e), o None or an expression
S='seed'
def hd(c): return S if not c or c[0][0] is None else c[0][0]
sg=lambda n:(n>0)-(n<0)
def cT(s,t):
    a,e=s;b,f=t
    if a is None: return nc(e,f) if b is None else -1
    if b is None: return 1
    return cmpE(a,b) or nc(e,f)
@memo
def cS(c,d):
    if not c: return -1 if d else 0
    if not d: return 1
    return cT(c[0],d[0]) or cS(c[1:],d[1:])
def s3(u,x):
    c=u[3]
    if not c or c[0][0] is None: return -1
    a=c[0][0]; r=cmpE(a,x)
    return r if r else (0 if c==((a,O),) else 1)
def s2(u,x):
    r=cmpE(u[2],x)
    return 1 if r>0 else s3(u,x) if r<0 else (0 if u[3]==() else 1)
def s1(u,x): return s2(u,x) if cmpE(u[1],x)<0 else 1
@memo
def cmpE(u,v):
    if u==S: return 0 if v==S else -1
    if v==S: return 1
    if u[0]<v[0]: return s1(u,v)
    if u[0]>v[0]: return -s1(v,u)
    r=cmpE(u[1],v[1])
    if r: return s2(u,v) if r<0 else -s2(v,u)
    r=cmpE(u[2],v[2])
    if r: return s3(u,v) if r<0 else -s3(v,u)
    return cS(u[3],v[3])
# 2.4
def srt(x): return all(cT(x[i],x[i+1])>=0 for i in range(len(x)-1))
def sad(x,y):
    if not y: return x
    if not x: return y
    return y if cT(x[0],y[0])<0 else (x[0],)+sad(x[1:],y)
def smu(x,f): return () if not x else x if f==O else ((x[0][0],add(x[0][1],f)),)
# 3.1 scripts: 'nil', ('say',p), (';',s,t), ('^',s,a)
N='nil'; say=lambda p:('say',p); sq=lambda s,t:(';',s,t); pw_=lambda s,a:('^',s,a)
@memo
def base(s): return frozenset() if s==N else frozenset([s[1]]) if s[0]=='say' else base(s[1])|base(s[2]) if s[0]==';' else base(s[1])
def live(s): return bool(base(s))
@memo
def cnf(s): return O if s==N else ONE if s[0]=='say' else add(cnf(s[1]),cnf(s[2])) if s[0]==';' else mul(cnf(s[1]),cnf(s[2]))
def sel(k,s):
    if s==N: return N
    if s[0]=='say': return s if k(s[1]) else N
    return sq(sel(k,s[1]),sel(k,s[2])) if s[0]==';' else pw_(sel(k,s[1]),s[2])
def process(i,x,t):
    if t==N: return x
    if t[0]=='say': return pw_(x,say(0)) if t[1]==i else sq(x,t)
    if t[0]==';': return process(i,process(i,x,t[1]),t[2])
    s,a=t[1:]
    if not live(a): return process(i,x,s)
    b=sel(lambda p:p==i,s); c=sel(lambda p:p!=i,s)
    return pw_(sq(x,c),pw_(b,a)) if live(b) else sq(x,pw_(c,a))
def read(d,w): return N if not w else process(d,say(w[0]),read(d+1,w[1:]))
# 3.2 sources: 'seed', ('r',t), ('m',p,q,K,w)
R=lambda t:('r',t); M=lambda p,q,K,w:('m',p,q,tuple(K),tuple(w))
def scoped(w,d): return all(w[k]<d+k for k in range(len(w)))
@memo
def legal(p): return True if p==S else legal(p[1]) if p[0]=='r' else legal(p[1]) and legal(p[2]) and all(map(legal,p[3])) and scoped(p[4],len(p[3]))
def sm(E,s):
    if s==N: return ()
    if s[0]=='say': return ((E[s[1]],O),) if s[1]<len(E) else ((None,O),)
    return sad(sm(E,s[1]),sm(E,s[2])) if s[0]==';' else smu(sm(E,s[1]),cnf(s[2]))
@memo
def ev(p,n):
    if p==S: return S
    if p[0]=='r': return ev(p[1],n+1)
    return (n,ev(p[1],n),ev(p[2],n),sm([ev(k,n) for k in p[3]],read(len(p[3]),p[4])))
# 3.4 trees: ('a',i), ('b',i,x,y,z)
A=[('a',i) for i in range(4)]; B=lambda i,x,y,z:('b',i,x,y,z)
def AX(X,s):
    if s==N: return A[0]
    if s[0]=='say': return X[s[1]] if s[1]<len(X) else A[1]
    if s[0]==';': return B(0,AX(X,s[1]),AX(X,s[2]),A[0])
    return B(1,AX(X,s[1]),AX([],s[2]),A[0]) if live(s[1]) else A[0]
@memo
def sh(p):
    if p==S: return A[2]
    if p[0]=='r': return B(3,A[0],A[0],sh(p[1]))
    return B(2,sh(p[1]),sh(p[2]),AX([sh(k) for k in p[3]],read(len(p[3]),p[4])))
@memo
def emb(s,t):
    if t[0]=='a': return s==t
    if any(emb(s,x) for x in t[2:]): return True
    return s[0]=='b' and s[1]==t[1] and all(emb(x,y) for x,y in zip(s[2:],t[2:]))
# 4
def tidS(c): return tuple((None if o is None else tid(o),e) for o,e in c)
@memo
def tid(u):
    if u==S: return S
    n,p,q,c=u; q1=tid(q); c1=tidS(c); w=(n,tid(p),q1,c1)
    return q1 if cmpE(w,q1)==0 else hd(c1) if cmpE(w,hd(c1))==0 else w
def join(d,w,z): return tuple(w)+tuple(p+len(w) if p>=d else p for p in z)
def tg(d,w): return tuple(d if p<3 else d+1+p-3 for p in w)
@memo
def pw(f):
    if f==O: return ()
    e,k,r=f; v=(0,)+tg(3,pw(e)); a=()
    for _ in range(k): a=join(3,a,v)
    return join(3,a,pw(r))
def digits(d,i,s): return () if not s else join(d,(i,)+tg(d,pw(s[0][1])),digits(d,i+1,s[1:]))
@memo
def real(i,u):
    if u==S: return S
    j,a,b,s=u
    p=M(real(j,a),real(j,b),[S if o is None else real(j,o) for o,e in s],digits(len(s),0,s))
    for _ in range(mon(j,i)): p=R(p)
    return p
def canon(p): return real(0,tid(ev(p,0)))
# 5.1 tapes: tuples of (entries, m)
act=lambda f,U:tuple((tuple(map(f,xs)),m) for xs,m in U)
slot=lambda U:len(U)+4
up=lambda o,W,U:act(lambda x:x if x<o else x+W,U)
dn=lambda o,W,U:act(lambda x:x if x<o else mon(x,W),U)
rel=lambda c,n,U:act(lambda x:x if x<3 else 3+min(c,n) if x==3 else x+n,U)
unr=lambda n,U:act(lambda x:x if x<3 else 3 if x<4+n else x-n,U)
node=lambda j,k:((0,1,2,j,k,k+1),3)
Stem=(((0,1,2),1),((0,1,2,3),1),((0,1,2,3,4),2))
F=(((0,1,2,3,4,5),3),((3,4,5,6),1),((3,4,5,6,7),2),((5,6,7,8),1),((0,1,2,6,8,9),3))
def Bl(P,j,k): return (((3,4,j,k,k+1),2),node(j,k+1),((3,4,j,k,k+2,k+3),3),node(j,k+3))+rel(mon(k,1),k,P)
def dbl(V,j,X): return X+rel(mon(j,3),mon(j,4)+len(X),V)
@memo
def T(k,j):
    if k==0: return up(5,mon(j,5),(((3,4,5,6),1),node(5,6)))
    a=T(k-1,j); g=j+len(a)
    return a+Bl((),j,g)+(((3,4,j,g+2,g+4,g+5),3),node(j,g+5))
def L(k,P,Q,j):
    t=T(k,j); j1=j+len(t); return t+dbl(Q,j1,Bl(P,j,j1))
@memo
def RR(k,p):
    if p==S: return F
    if p[0]=='r': return RR(k+1,p[1])
    _,p0,q0,K,w=p; d=len(K); P=RR(k,p0);Q=RR(k,q0);U=P+L(k,P,Q,slot(P)); o=slot(U); l=L(k,P,Q,o)
    ls=[]
    for x in w:
        W=sum(ls)
        b=up(o,W,dbl(RR(k,K[x]),o,l)) if x<d else (node(o+sum(ls[:x-d]),o+W),)
        U+=b; ls.append(len(b))
    return U
def prt(p): return Stem+RR(0,canon(p))
# 5.4; undefined is None
@memo
def D(m,k,P):
    if P==F: return S
    if m==0 or P[:5]!=F or len(P)<len(T(k,5))+19: return None
    r=Mv(m-1,k,P)
    if r is not None: return r
    t=D(m-1,k+1,P)
    return None if t is None else R(t)
def Mv(m,k,P):
    for i in range(len(P)):
        P1=P[:i]; j=slot(P1); j1=j+len(T(k,j)); b=Bl(P1,j,j1); H=P1+T(k,j)+b; de=mon(j1,4)+len(b)
        if P[:len(H)]!=H: continue
        p=D(m,k,P1)
        if p is None: continue
        Z=P[len(H):]
        for n in range(len(Z)+1):
            Y=Z[:n]; Y1=unr(de,Y)
            if rel(mon(j1,3),de,Y1)!=Y: continue
            q=D(m,k,Y1)
            if q is None: continue
            ev_=stream(m,k,p,q,Z[n:])
            if ev_ is not None: return pack(p,q,ev_)
    return None
def stream(m,k,p,q,V0):
    P=RR(k,p);Q=RR(k,q);o=slot(P+L(k,P,Q,slot(P)));l=L(k,P,Q,o);la=len(l)
    @memo
    def St(xs,V):
        if not V: return ()
        W=sum(xs)
        for i in range(len(xs)):
            if V[0]==node(o+sum(xs[:i]),o+W):
                r=St(xs+(1,),V[1:])
                if r is not None: return (i,)+r
        if V[:la]==up(o,W,l):
            for n in range(mon(len(V),la)+1):
                Y=V[la:la+n]; de=mon(o,4)+la; Y1=unr(de,dn(o,W,Y))
                if up(o,W,rel(mon(o,3),de,Y1))!=Y: continue
                e=D(m,k,Y1)
                if e is None: continue
                r=St(xs+(la+n,),V[la+n:])
                if r is not None: return (e,)+r
        return None
    return St((),V0)
def pack(p,q,es):
    d=len(es)
    return M(p,q,[S if isinstance(e,int) else e for e in es],[d+e if isinstance(e,int) else i for i,e in enumerate(es)])
def parse(U): return D(mon(len(U)-3,20),0,U[3:]) if U[:3]==Stem else None
# 10.1
@memo
def ord_(x): return (ONE if x[1]==1 else O) if x[0]=='a' else add(ord_(x[2]),ord_(x[3])) if x[1]==0 else mul(ord_(x[2]),ord_(x[3])) if x[1]==1 else O
@memo
def val(n,x):
    if x[0]=='a': return [(),((None,O),),((S,O),),()][x[1]]
    _,i,a,b,c=x
    if i==0: return sad(val(n,a),val(n,b))
    if i==1: return smu(val(n,a),ord_(b))
    if i==2: return (((n,hd(val(n,a)),hd(val(n,b)),val(n,c)),O),)
    return val(n+1,c)
@memo
def lv(x): return x[1] in(1,2) if x[0]=='a' else lv(x[2]) or lv(x[3]) if x[1]==0 else lv(x[2]) if x[1]==1 else True if x[1]==2 else lv(x[4])
@memo
def Ex(x): return x[1]<2 if x[0]=='a' else x[4]==A[0] and x[1]<2 and Ex(x[2]) and Ex(x[3]) and (x[1]==0 or lv(x[2]))
@memo
def Src(x): return x[1]==2 if x[0]=='a' else (Src(x[2]) and Src(x[3]) and Am(x[4])) if x[1]==2 else x[1]==3 and x[2]==x[3]==A[0] and Src(x[4])
@memo
def Am(x):
    if Src(x): return True
    if x[0]=='a': return x[1]<2
    return x[4]==A[0] and (x[1]==0 and Am(x[2]) and Am(x[3]) or x[1]==1 and Am(x[2]) and Ex(x[3]) and lv(x[2]))
# 12
@memo
def reduced(u):
    return u==S or all(map(reduced,(u[1],u[2])+tuple(o for o,e in u[3] if o is not None))) and cmpE(u,u[2])!=0 and cmpE(u,hd(u[3]))!=0
@memo
def printable(i,u): return u==S or i<=u[0] and printable(u[0],u[1]) and printable(u[0],u[2]) and srt(u[3]) and all(o is not None and printable(u[0],o) for o,e in u[3])
def app(x,t):
    if t==N: return x
    if t[0]=='say': return sq(x,t)
    if t[0]==';': return app(app(x,t[1]),t[2])
    return sq(x,t) if live(t[2]) else app(x,t[1])
def sk(s): return s if s==N or s[0]=='say' else sq(sk(s[1]),sk(s[2])) if s[0]==';' else ('^',sk(s[1]),cnf(s[2]))
def fsk(f,s): return s if s==N else say(f(s[1])) if s[0]=='say' else sq(fsk(f,s[1]),fsk(f,s[2])) if s[0]==';' else ('^',fsk(f,s[1]),s[2])
