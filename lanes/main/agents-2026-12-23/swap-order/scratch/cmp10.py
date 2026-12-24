# written from finite-paper/PROOF.md (sections 1.4, 2, 9, 10) only
import sys, random, itertools
from functools import lru_cache
sys.setrecursionlimit(100000)
# notation: () or (e,n,r). expr: 'S' or (n,p,q,c); sum: tuple of (o,e), o None or expr
C=lru_cache(maxsize=None)
@C
def cn(x,y):
    if not x or not y: return (len(x)>0)-(len(y)>0)
    return cn(x[0],y[0]) or (x[1]>y[1])-(x[1]<y[1]) or cn(x[2],y[2])
def ct(s,t):
    (a,e),(b,f)=s,t
    if a is None or b is None:
        if a is None and b is None: return cn(e,f)
        return -1 if a is None else 1
    return cx(a,b) or cn(e,f)
@C
def cs(c,d):
    if not c or not d: return (len(c)>0)-(len(d)>0)
    return ct(c[0],d[0]) or cs(c[1:],d[1:])
def s3(u,x):
    c=u[3]
    if not c or c[0][0] is None: return -1
    a,e=c[0]; r=cx(a,x)
    if r: return r
    return 0 if c==((a,()),) else 1
def s2(u,x):
    r=cx(u[2],x)
    if r>0: return 1
    if r<0: return s3(u,x)
    return 0 if not u[3] else 1
def s1(u,x): return s2(u,x) if cx(u[1],x)<0 else 1
@C
def cx(u,v):
    if u=='S' or v=='S': return (u!='S')-(v!='S')
    if u[0]<v[0]: return s1(u,v)
    if u[0]>v[0]: return -s1(v,u)
    r=cx(u[1],v[1])
    if r: return s2(u,v) if r<0 else -s2(v,u)
    r=cx(u[2],v[2])
    if r: return s3(u,v) if r<0 else -s3(v,u)
    return cs(u[3],v[3])
# trees: 'c', ('g',t), ('f',a,b,d)
def nu(k):
    t='c'
    for _ in range(k): t=('f',t,'c','c')
    return t
@C
def eps(x): return 'c' if not x else ('f',nu(x[1]-1),eps(x[0]),eps(x[2]))
ABS=False
@C
def tau(i,u):
    if u is None: return 'c'
    if u=='S': return ('g','c')
    n,p,q,c=u
    t=('f',tau(n,p),tau(n,q),sig(n,c))
    for _ in range(n if ABS else max(n-i,0)): t=('g',t)
    return t
@C
def sig(i,s): return 'c' if not s else ('f',tau(i,s[0][0]),eps(s[0][1]),sig(i,s[1:]))
@C
def emb(s,t):
    if s=='c': return True      # c is in every tree
    if t=='c': return False
    if t[0]=='g': return emb(s,t[1]) or (s[0]=='g' and emb(s[1],t[1]))
    return any(emb(s,x) for x in t[1:]) or (s[0]=='f' and all(emb(a,b) for a,b in zip(s[1:],t[1:])))
def orx(u,i): return u=='S' or (i<=u[0] and orx(u[1],u[0]) and orx(u[2],u[0]) and ors(u[3],u[0]))
def ors(s,j): return all(ct(a,b)>=0 for a,b in zip(s,s[1:])) and all(o is None or orx(o,j) for o,_ in s)
def check(us,ss,I,bad,cnt):
    for i in I:
        U=[(u,tau(i,u)) for u in us if orx(u,i)]; S=[(s,sig(i,s)) for s in ss if ors(s,i)]
        for j in I:
            if j<i: continue
            V=[(v,tau(j,v)) for v in us if orx(v,j)]; T=[(t,sig(j,t)) for t in ss if ors(t,j)]
            for v,tv in V:
                for u,tu in U:
                    cnt['A']=cnt.get('A',0)+1
                    if emb(tu,tv):
                        cnt['Ae']=cnt.get('Ae',0)+1
                        if cx(u,v)>0: bad.append(('A',i,j,u,v))
                for s,s_ in S:
                    cnt['C']=cnt.get('C',0)+1
                    if emb(s_,tv):
                        cnt['Ce']=cnt.get('Ce',0)+1
                        if cs(s,((v,()),))>0: bad.append(('C',i,j,s,v))
            for t,tt in T:
                for u,tu in U:
                    cnt['B']=cnt.get('B',0)+1
                    if emb(tu,tt):
                        cnt['Be']=cnt.get('Be',0)+1
                        if not t or t[0][0] is None or cx(u,t[0][0])>0: bad.append(('B',i,j,u,t))
                for s,s_ in S:
                    cnt['D']=cnt.get('D',0)+1
                    if emb(s_,tt):
                        cnt['De']=cnt.get('De',0)+1
                        if cs(s,t)>0: bad.append(('D',i,j,s,t))
N0=(); N1=((),1,()); N2=((),2,()); W=(N1,1,()); W1=(N1,1,N1); W2=(N1,2,()); WW=(W,1,())
nots=[N0,N1,N2,((),3,()),W,W1,W2,WW,(N2,1,()),(N2,1,W1)]
def nf(x): return not x or (nf(x[0]) and nf(x[2]) and (not x[2] or cn(x[2][0],x[0])<0))
assert all(map(nf,nots))
badn=[(x,y) for x in nots for y in nots if emb(eps(x),eps(y)) and cn(x,y)>0]
def layer(ex,ens,st,maxlen):
    terms=[(o,e) for o in [None]+ex for e in ens]
    sums=[()]
    lvl=[()]
    for _ in range(maxlen):
        lvl=[(t,)+s for s in lvl for t in terms if not s or ct(t,s[0])>=0]; sums+=lvl
    return sums
def rnd(rng,d,i):
    if d==0 or rng.random()<.2: return 'S'
    n=i+rng.choice([0,0,1,1,2])
    return (n,rnd(rng,d-1,n),rnd(rng,d-1,n),rsum(rng,d-1,n))
def rsum(rng,d,n):
    L=[(None if rng.random()<.3 else rnd(rng,d,n),rng.choice(nots[:8] if rng.random()<.5 else nots[:2])) for _ in range(rng.choice([0,1,1,2,3]))]
    from functools import cmp_to_key
    return tuple(sorted(L,key=cmp_to_key(ct),reverse=True))
if __name__=='__main__':
    print('notations bad',badn)
    # exhaustive: depth 1, sums of <=2 terms over seed/none and 3 exponents, stages 0..2
    ens=[N0,N1,W]
    s0=layer(['S'],ens,0,2)
    e1=['S']+[(n,'S','S',c) for n in range(3) for c in s0]
    bad=[];cnt={}
    check(e1,s0,range(3),bad,cnt); print('depth1',len(e1),len(s0),cnt,'bad',len(bad),bad[:3])
    # depth 2, small
    e1s=['S']+[(n,'S','S',c) for n in range(3) for c in [(),(('S',N0),),((None,N0),),((None,N1),)]]
    sm1=layer(e1s,[N0,N1],0,1)
    e2=e1s+[(n,p,q,c) for n in range(2) for p in e1s[:7] for q in e1s[:7] for c in sm1 if orx((n,p,q,c),0)]
    e2=list(dict.fromkeys(e2)); print(len(e2),len(sm1))
    rng=random.Random(5); 
    bad=[];cnt={}
    check(rng.sample(e2,min(700,len(e2))),sm1,range(3),bad,cnt); print('depth2',cnt,'bad',len(bad),bad[:3])
    bad=[];cnt={}
    for seed in range(6):
        rng=random.Random(100+seed)
        us=list({rnd(rng,3,0) for _ in range(500)}); ss=list({rsum(rng,2,0) for _ in range(300)})
        us=[u for u in us if len(str(u))<500]; ss=[u for u in ss if len(str(u))<500]
        check(us,ss,range(2),bad,cnt)
    print('random',cnt,'bad',len(bad),bad[:3])
    # laws 8.4, 8.6
    b84=[u for u in e2 if u!='S' and (cx(u[1],u)>=0 or cx(u[2],u)>0 or (cx(u[2],u)==0 and u[3]) or cs(u[3],((u,()),))>0)]
    print('8.4 bad',len(b84))
    # absolute stages (15.6)
    ABS=True; tau.cache_clear(); sig.cache_clear()
    best=None
    pool=sorted(e2+e1,key=lambda u:len(str(u)))[:500]
    for v in pool:
        for u in pool:
            if orx(u,0) and orx(v,0) and emb(tau(0,u),tau(0,v)) and cx(u,v)>0:
                k=len(str(u))+len(str(v))
                if best is None or k<best[0]: best=(k,u,v)
    print('absolute stages: smallest counterexample',best)
