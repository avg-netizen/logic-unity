"""ladder-ordinals: the value maps of PROOF.md on finite parts.
Ordinals: a tuple of atoms, not increasing; an atom (d,a,b,x) in normal form stands for phi(d,a,b,x), d a number, a, b, x ordinals; (0,0,0,x) for omega^x.
For each system: the comparator of the expressions against the comparison of the values; values below the bound; each normal form below the bound is a value.
usage: lad.py rounds seed [noshift] [x=2 | x=4]"""
import sys,os,random
from collections import Counter
from functools import lru_cache,cmp_to_key
sys.dont_write_bytecode=True; here=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[here+'/../../paper-read/scratch']
from defs import S,O,cmpE,cT
memo=lru_cache(maxsize=None); NOSHIFT='noshift' in sys.argv
Z=()
# ---- ordinals
def num(n): return ((0,Z,Z,Z),)*n
@memo
def co(x,y):
    for p,q in zip(x,y):
        c=ca(p,q)
        if c: return c
    return (len(x)>len(y))-(len(x)<len(y))
@memo
def ca(p,q):
    if p==q: return 0
    i=next(i for i in range(4) if p[i]!=q[i]); c=(p[0]>q[0])-(p[0]<q[0]) if i==0 else co(p[i],q[i])
    if c>0: return -ca(q,p)
    # p has the smaller place i: p<q iff all later places of p are below q (normal forms: never equal)
    return -1 if all(co(y,(q,))<0 for y in p[i+1:]) else 1
def add(x,y): return y if not x else x if not y else tuple(p for p in x if ca(p,y[0])>=0)+y
def lex(p,q):
    for i in range(3):
        if p[i]!=q[i]: return (p[0]>q[0])-(p[0]<q[0]) if i==0 else co(p[i],q[i])
    return 0
@memo
def phi(d,a,b,x):
    """phi(d,a,b,x) as an ordinal; it is one of its places z if this is a fixed point"""
    c=(d,a,b,x)
    for i in (1,2,3):
        z=c[i]
        if len(z)!=1 or any(c[i+1:]) or any(co(y,z)>=0 for y in c[1:i]): continue
        q=z[0]; pre=0
        for k in range(i):
            if c[k]!=q[k]: pre=((c[k]>q[k])-(c[k]<q[k])) if k==0 else co(c[k],q[k]); break
        if pre<0: return z
    return (c,)
# ---- the systems
ONE=(0,S,S,()); OM=(0,S,S,((ONE,O),)); ELL=(0,S,OM,()); GAM=(0,ONE,S,())
W=lambda i:(4,S,S,((S,O),)*i)
shape={ # allowed n, p, q, s
 'codes':lambda n,p,q,s: n==0 or n==1 and p==q==S,
 'M':   lambda n,p,q,s: n==0 or n==1 and p==S or n==2 and p==q==S,
 'Ml':  lambda n,p,q,s: n==0 or n==1 and p==S or n==2 and p==S and cmpE(q,ELL)<=0,
 'Mg':  lambda n,p,q,s: n==0 or n==1 and p==S or n==2 and p==S and cmpE(q,GAM)<=0,
 'F':   lambda n,p,q,s: n==0 or n in(1,2) and p==S or n==3 and p==q==S,
 'K':   lambda n,p,q,s: n<4,
 'K+':  lambda n,p,q,s: n<4 or n==4 and p==q==S and s in [((S,O),)*i for i in range(3)]}
wide=lambda y: y in('K','K+')
def coord(y,n,p): return (n,p) if wide(y) else (0,p) if n==0 else (1,num(n-1))
def R(d,a,b,x):
    if d==0 and a==b==Z: return add(num(1),x)
    j=Z if NOSHIFT or b or phi(d,a,Z,Z)!=a else num(1)
    return phi(d,a,b,add(j,x))
@memo
def r(y,u):
    if u==S: return Z
    n,p,q,s=u; d,a=coord(y,n,r(y,p))
    return R(d,a,r(y,q),sg(y,s))
@memo
def sg(y,s):
    o=Z
    for u,_ in s: o=add(o,phi(0,Z,Z,r(y,u)))
    return o
top={'codes':(1,Z,num(1),Z),'M':(1,num(1),num(1),Z),'Ml':(1,num(1),add(r('K',ELL),num(1)),Z),'Mg':(1,num(1),add(r('K',GAM),num(1)),Z),'F':(1,num(2),num(1),Z),'K':(4,Z,Z,Z),'K+':(4,Z,Z,num(3))}
for w in sys.argv:
    if w[:2]=='x=': top['K+']=(4,Z,Z,num(int(w[2:])))  # control: another bound for K+
srt=lambda xs: tuple(sorted(((x,O) for x in xs),key=cmp_to_key(cT),reverse=True))
def rx(rng,y,d,P):
    if d==0 or rng.random()<.2: return rng.choice([S,ONE,OM,ELL,GAM]+([W(i) for i in range(3)] if y=='K+' else []))
    x=lambda: rng.choice(P) if P and rng.random()<.6 else rx(rng,y,d-1,P)
    while 1:
        n=rng.randrange(5); p=x() if rng.random()<.5 else S; q=x() if rng.random()<.7 else S; s=srt([x() for _ in range(rng.choice([0,0,1,1,2]))])
        if shape[y](n,p,q,s): return (n,p,q,s)
# ---- back from the ordinals
def inv(y,o):
    """an expression with the value o < top"""
    if o==Z: return S
    if len(o)==1 and phi(0,Z,Z,o)==o:
        d,a,b,x=o[0]
        if not b and phi(d,a,Z,Z)==a: x=x[1:] if x and x[0]==(0,Z,Z,Z) else x
        if wide(y): n,p=d,inv(y,a)
        elif d==0: n,p=0,inv(y,a)
        else: n,p=1+len(a),S; assert a==num(len(a)),'second place'
        u=(n,p,inv(y,b),ivs(y,x))
    else: u=(0,S,S,ivs(y,o[1:] if o[0]==(0,Z,Z,Z) else o))
    assert shape[y](*u),'shape'
    return u
def ivs(y,x): return tuple((inv(y,q[3] if q[:3]==(0,Z,Z) else (q,)),O) for q in x)
def ro(rng,y,d,P):
    if d==0 or rng.random()<.15: return rng.choice([Z,num(1),num(2),phi(0,Z,Z,num(1))])
    x=lambda: rng.choice(P) if P and rng.random()<.6 else ro(rng,y,d-1,P)
    if rng.random()<.25: return add(x(),x())
    dd=rng.randrange(top[y][0]+1); z=lambda: x() if rng.random()<.6 else Z
    return phi(dd,rng.choice([Z,num(1),num(2)]) if dd and not wide(y) else z(),z(),z())
def main():
    rounds,seed=int(sys.argv[1]),int(sys.argv[2]); bad=0
    for y in shape:
        n,b=Counter(),Counter()
        for t in range(rounds):
            rng=random.Random(seed+t); P=[]
            for d in(1,2,3): P=list(dict.fromkeys(P+[u for u in (rx(rng,y,d,P) for _ in range(50)) if len(str(u))<1500]))
            if y=='K+': P=[W(i) for i in range(3)]+P
            P=P[:90]
            for u in P:
                n['value']+=1; b['value not below the bound']+=co(r(y,u),(top[y],))>=0
                for v in P: n['pair']+=1; e=cmpE(u,v); n['equal, not the same']+=e==0 and u!=v; b['order']+=e!=co(r(y,u),r(y,v))
            Q=[Z]
            for d in(1,2,3): Q=list(dict.fromkeys(Q+[o for o in (ro(rng,y,d,Q) for _ in range(60)) if len(str(o))<1500 and co(o,(top[y],))<0]))
            if y=='K+': Q+=[phi(4,Z,Z,num(i)) for i in range(4) if ca((4,Z,Z,num(i)),top[y])<0]
            for o in Q:
                n['ordinal']+=1; n['epsilon']+=phi(0,Z,Z,o)==o
                try: b['not a value']+=r(y,inv(y,o))!=o
                except AssertionError as x: b['not a value: '+str(x)]+=1
        # the bound itself: is there a value at or above it, and is each larger bound wrong
        try: over=r(y,inv(y,(top[y],)))==(top[y],)
        except AssertionError: over=False
        b['the bound is a value']+=over
        bad+=sum(b.values()); print(y,dict(n),'BAD',{k:v for k,v in b.items() if v})
    print('failures',bad)
main()
