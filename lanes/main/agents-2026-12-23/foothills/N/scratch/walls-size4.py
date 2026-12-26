# Table P(1)={1}, P(2)={0}: an ordinal for every forest, one collapse only (hydra with TWO labels plus an index at eps).
# The first two versions (walls-size.py, walls-size2.py) had a WRONG rule for the calls (context A dropped): their output means nothing.
# Here the call is that of RoadFootReachMono.Step: plug (A++B) (S i) -> plug (A++B) (it S (i-1) A n).
# Terms, O = Omega_1: ('w',v)=w^v and ('0',a)=theta0(a) countable; ('W',x)=w^(O+x); ('E',j)=eps_(O+j).
import sys, random
from functools import lru_cache, cmp_to_key
sys.setrecursionlimit(1000000)
CL={'w':0,'0':0,'W':1,'E':1}
@lru_cache(None)
def cp(a,b):
    if a==b: return 0
    if CL[a[0]]!=CL[b[0]]: return -1 if CL[a[0]]<CL[b[0]] else 1
    if a[0]==b[0]:
        c=ct(a[1],b[1])
        if a[0]!='0' or c==0: return c
        if c>0: return -cp(b,a)
        return -1 if all(ct(p,(b,))<0 for p in K(a[1])) else 1
    if a[0] in 'wW': return -1 if ct(a[1],(b,))<0 else 1
    return -cp(b,a)
@lru_cache(None)
def ct(a,b):
    for x,y in zip(a,b):
        c=cp(x,y)
        if c: return c
    return (len(a)>len(b))-(len(a)<len(b))
def add(a,b): return tuple(sorted(a+b,key=cmp_to_key(cp),reverse=True))
@lru_cache(None)
def K(b):
    r=set(); s=()
    for p in b:
        if CL[p[0]]==0: s+=(p,)
        else: r|=K(p[1])
    if s: r.add(s)
    return frozenset(r)
def top(S):
    m=()
    for t in S:
        if ct(t,m)>0: m=t
    return m
def fix(x,c): return x if len(x)==1 and x[0][0]==c else None
def W(x): return fix(x,'E') or (('W',x),)
def w(x): return fix(x,'0') or (('w',x),)
@lru_cache(None)
def idx(x):
    m=()
    for p in x:
        t=p[1] if p[0]=='E' else idx(p[1]) if p[0]=='W' else ()
        if ct(t,m)>0: m=t
    return m
OM=(('W',()),)
def th(a,s): return (('0',add(W(a),top(K(s)))),)       # what stands before is a small summand only
def big(i): return tuple(p for p in i if CL[p[0]]==1)
@lru_cache(None)
def v(X): return (('0',B(X)),)                      # bottom, contents of kind 2
@lru_cache(None)
def B(r):                                            # row at the bottom, in kind 0, in kind 2
    s=()
    for k,X in r:
        i=idx(s)
        if k==0: t=W(B(X))
        elif k==1: t=(('E',add(i,th(add((('E',add(big(i),OM)),),A(X)),s))),)
        else: t=(('E',add(i,(('W',v(X)),))),)
        s=add(s,t)
    return s
@lru_cache(None)
def A(r):                                            # row in kind 1
    s=()
    for k,X in r:
        if k==0: t=th(B(X),s)
        elif k==1: t=W(A(X))
        else: t=(('E',add(idx(s),w(v(X)))),)
        s=add(s,t)
    return s
P={1:1,2:0}
def path(r):
    c=[]
    while r[-1][1]: c.append((r[:-1],r[-1][0])); r=r[-1][1]
    return c,r[:-1],r[-1][0]
def plug(c,X):
    for S,k in reversed(c): X=S+((k,X),)
    return X
def calls(r,ns):
    c,S,i=path(r)
    if i==0:
        if not c: yield S; return
        Q,j=c[-1]
        for n in ns: yield plug(c[:-1],Q+((j,S),)*(n+1))
        return
    a=len(c)
    while a and c[a-1][1]==P[i]: a-=1
    for n in ns:
        X=S
        for _ in range(n): X=S+((i-1,plug(c[a:],X)),)
        yield plug(c,X)
def show(r): return ''.join(str(k)+('('+show(X)+')' if X else '') for k,X in r)
@lru_cache(None)
def forests(n):
    if n==0: return ((),)
    return tuple(p+((k,X),) for m in range(n) for p in forests(m) for X in forests(n-1-m) for k in range(3))
def size(r): return sum(1+size(X) for _,X in r)
if __name__=='__main__':
    N=int(sys.argv[1]); bad=tot=0; ex=[]
    for n in range(1,N+1):
        for r in forests(n):
            for y in calls(r,(0,1,2,3)):
                tot+=1
                if ct(v(y),v(r))>=0: bad+=1; ex.append((r,y))
        print('size',n,'forests',len(forests(n)),'calls so far',tot,'not falling',bad,flush=True)
        if bad: break
    for r,y in ex[:14]: print('  ',show(r),'->',show(y))
    random.seed(1); tot=bad=0; ex=[]
    for _ in range(int(sys.argv[2])):
        r=random.choice(forests(random.randint(3,N)))
        for t in range(200):
            if not r or size(r)>250: break
            y=random.choice(list(calls(r,(0,1,1,2)))); tot+=1
            if ct(v(y),v(r))>=0: bad+=1; ex.append((r,y))
            r=y
    print('random runs',sys.argv[2],'calls',tot,'not falling',bad)
    for r,y in sorted(ex,key=lambda t:size(t[0]))[:10]: print('  ',show(r),'->',show(y))
