# walls-exact.py N NCALLS [H]: table P(1)={1}, P(2)={0}. Tests the two conditions "calls fall" and "no smaller value is left out"
# for the rows C of the part F: C = rows of points 0(Z); Z = rows of points 0(Z), 1(C), 2(C). With H also 2(X), X any row with kinds 0 and 1.
# Readings: Z in a point 0 (a leaf 1 stops, a leaf 2 goes on), B for closed rows, A in a point 1. Values of other forests from this file are NOT trusted.
# Ordinals = tuples of principal terms, descending. Countable: ('w',x)=w^x, ('p',a)=psi0(a). Uncountable: ('O',)=Omega, ('W',x)=w^x, ('E',j)=eps_j, j>Omega.
import sys
from functools import lru_cache
sys.setrecursionlimit(1000000)
class Bad(Exception): pass
CL={'w':0,'p':0,'O':1,'W':1,'E':1}
O=('O',); OM=(O,); ONE=(('w',()),)
def isE(p): return p[0] in 'pOE'
@lru_cache(None)
def cp(a,b):
    if a==b: return 0
    if CL[a[0]]!=CL[b[0]]: return -1 if CL[a[0]]<CL[b[0]] else 1
    x,y=a[0],b[0]
    if x==y: return ct(a[1],b[1])
    if x in 'wW': return -1 if ct(a[1],(b,))<0 else 1       # b is an eps-number
    if y in 'wW': return -cp(b,a)
    return -1 if x=='O' else 1
@lru_cache(None)
def ct(a,b):
    for x,y in zip(a,b):
        c=cp(x,y)
        if c: return c
    return (len(a)>len(b))-(len(a)<len(b))
def plus(a,b):                      # ordinary sum; Bad if something is absorbed
    if a and b and cp(a[-1],b[0])<0: raise Bad('absorbed')
    return a+b
def pw(x):
    if len(x)==1 and isE(x[0]): return x
    return (('W' if unc(x) else 'w',x),)
def unc(x): return tuple(p for p in x if CL[p[0]])
def cnt(x): return tuple(p for p in x if not CL[p[0]])
def eps(j): return OM if j==OM else (('E',j),)
def G(x):                           # the psi0-arguments of the countable parts
    r=set()
    for p in x:
        if p[0]=='p': r.add(p[1]); r|=G(p[1])
        elif p[0]!='O': r|=G(p[1])
    return r
def psi(a):
    if any(ct(g,a)>=0 for g in G(a)): raise Bad('psi not normal')
    return (('p',a),)
def lg(b):
    a=unc(b); return join(psi(a),cnt(b)) if a else b
def index(s):                       # s must be empty or one eps-number: index
    if len(s)!=1 or s[0][0] not in 'OE': raise Bad('absorbed by an eps-number')
    return OM if s[0]==O else s[0][1]
def Wo(x): return pw(plus(OM,x)) if not unc(x) else pw(OM+x if cp(O,x[0])>=0 else x)     # w^(Omega+x); Omega may be absorbed
def join(a,b):                      # sum in which a smaller beginning may disappear
    n=len(a)
    while n and b and cp(a[n-1],b[0])<0: n-=1
    return a[:n]+b
@lru_cache(None)
def B(r):
    b=()
    for n,(k,X) in enumerate(r):
        S=r[:n]
        if k==0:
            z=Z(X); b=join(eb(lg(b)),Wo(z)) if unc(z) else join(b,pw(z))
        elif k==1: b=join(b,Z(S+((1,X),))) if unc(Z(S)) else plus(b,Wo(A(X)))      # S goes into points 0, where its leaves 2 count
        elif X: b=join(b,Z(S+((2,X),)))
        elif not S: b=eps(OM+ONE)
        else:
            if not unc(Z(S)): raise Bad('absorbed')
            b=join(b,Z(S+((1,S+((2,()),)),)))                                      # S 2 has the same calls as S 1(S 2)
    return b
@lru_cache(None)
def rk(r): return lg(B(r))
def split(i): return unc(i),cnt(i)
def U(i): return Wo(OM) if not i else eps(plus(i,OM))
def mxs(T):
    m=()
    for t in T:
        if ct(t,m)>0: m=t
    return m
OO=('W',(O,O))                      # Omega^2 = w^(Omega+Omega)
def eb(s):                        # psi0-argument of the greatest eps-number <= s (0 if there is none)
    return s[0][1] if s and s[0][0]=='p' else eb(s[0][1]) if s and s[0][0]=='w' and s[0][1] else ()
def eadd(b,r):                      # psi0(b) = eps_i, then eps_(i+w^r) = psi0(result); d: r is or contains a number psi0(d) that is itself a fixed point here
    t=Wo(r); n=join(b,t); d=mxs(G(r))
    if d and ct(d,n)>=0:
        d1=tuple(p for p in d if cp(p,OO)>=0)                                       # the part of d from Omega^2 on: psi0(d1) = eps_psi0(d1)
        return d if r==(('p',d),) and d1==d else join(d1,t)
    return n
@lru_cache(None)
def Z(r):
    s=(); b=()                      # b: the row in reading B as long as s is countable
    for k,X in r:
        if k==0:
            t=pw(Z(X))
            if unc(s): s=join(s,t)
            elif unc(t):
                if s: raise Bad('absorbed')
                s=t
            else: s=join(s,t)
        elif k==1:
            if not unc(s): b=eadd(eb(s),A(X)); s=lg(b); continue
            i,c=split(index(s)); a=A(X)
            if not unc(a): c=plus(c,pw(a))
            else:
                a1=a[1:] if a[0]==O else a                                        # a = Omega + a1
                u=U(i); m=pw(u+a1 if not a1 or cp(u[0],a1[0])>=0 else a1)           # u * w^a1
                if c and (len(c)>1 or c[0][0]!='p'): raise Bad('absorbed')
                c=psi(plus(c[0][1],m) if c else m)
            s=eps(i+c)
        else:
            if s and not unc(s): raise Bad('absorbed')
            s=eps(plus(index(s) if s else (),Wo(rk(X))))
    return s
@lru_cache(None)
def A(r):
    if all(k==0 for k,_ in r): return rk(r)                                       # nothing leaves the row: a countable number
    s=()
    for k,X in r:
        if k==0:
            if not s: raise Bad('absorbed')
            s=plus(s,pw(Z(X)))
        elif k==1: s=plus(s,Wo(A(X)))
        else:
            if s==OM: raise Bad('absorbed')
            s=eps(plus(index(s) if s else OM,pw(rk(X))))
    return s
def val(r):
    try: return rk(r)
    except Bad: return None
P={1:1,2:0}
def path(r):
    c=[]
    while r[-1][1]: c.append((r[:-1],r[-1][0])); r=r[-1][1]
    return c,r[:-1],r[-1][0]
def plug(c,X):
    for S,k in reversed(c): X=S+((k,X),)
    return X
def call(r,n):
    c,S,i=path(r)
    if i==0:
        if not c: return S
        Q,j=c[-1]; return plug(c[:-1],Q+((j,S),)*(n+1))
    a=len(c)
    while a and c[a-1][1]==P[i]: a-=1
    X=S
    for _ in range(n): X=S+((i-1,plug(c[a:],X)),)
    return plug(c,X)
def show(r): return ''.join(str(k)+('('+show(X)+')' if X else '') for k,X in r)
# The part F: closed rows C = rows of points 0(Z); Z = rows of points 0(Z), 1(C), 2(X), X in C or X a row with kinds 0 and 1 only.
@lru_cache(None)
def two(n): return ((),) if n==0 else tuple(p+((k,X),) for m in range(n) for p in two(m) for X in two(n-1-m) for k in (0,1))
@lru_cache(None)
def rowsC(n): return ((),) if n==0 else tuple(p+((0,X),) for m in range(n) for p in rowsC(m) for X in rowsZ(n-1-m))
@lru_cache(None)
def rowsZ(n): return ((),) if n==0 else tuple(p+q for m in range(n) for p in rowsZ(m) for q in [((0,X),) for X in rowsZ(n-1-m)]+[((1,X),) for X in rowsC(n-1-m)]+[((2,X),) for X in (dict.fromkeys(rowsC(n-1-m)+two(n-1-m)) if H else rowsC(n-1-m))])
H=len(sys.argv)>3
forests=rowsC
def st(x):
    d={'O':'O'}; o=[]
    for p in x:
        if p[0]=='O': o.append('O')
        elif p==('w',()): o.append('1')
        else: o.append({'w':'w^','W':'w^','p':'psi','E':'eps'}[p[0]]+'('+st(p[1])+')')
    return '+'.join(o) or '0'
if __name__=='__main__':
    from functools import cmp_to_key
    N=int(sys.argv[1]); M=int(sys.argv[2]); V={}; tot=0
    for n in range(N+1):
        for r in forests(n):
            tot+=1; v=val(r)
            if v is not None: V.setdefault(v,[]).append(r)
    L=sorted(V,key=cmp_to_key(ct)); print('forests',tot,'with a value',sum(map(len,V.values())),'different values',len(L),flush=True)
    up=ab=left=0; e1=[];e2=[];e3=[]; nw=0
    for q,v in enumerate(L):
        for r in V[v]:
            if not r: continue
            nw+=1; best=None
            for n in range(M):
                y=call(r,n); vy=val(y)
                if vy is None:
                    ab+=1; e2.append((r,y)); continue
                if ct(vy,v)>=0: up+=1; e1.append((r,y))
                elif best is None or ct(vy,best)>0: best=vy
                if best is not None and ct(L[q-1],best)<=0 and n>=2: break
            if best is None or ct(L[q-1],best)>0: left+=1; e3.append((r,V[L[q-1]][0]))
    print('starts',nw,'| calls not falling',up,'| calls to a forest without a value',ab,'| starts with a value left out',left)
    sz=lambda r:sum(1+sz(X) for _,X in r)
    for name,e in(('not falling',e1),('not normal',e2),('left out (start, value of)',e3)):
        for r,y in sorted(e,key=lambda t:sz(t[0]))[:12]: print('  ',name,show(r),'->',show(y),'  ',st(val(r))[:110])
