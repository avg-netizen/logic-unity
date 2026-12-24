# Claim a: a map Q from canonical expressions to terms over c, g (1 place), f (3 places).
# Test: Q u embedded in Q v  =>  u <= v. Definitions: paper-read/scratch/defs.py.
import sys,random,itertools,os
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../paper-read/scratch'))
from defs import *
C=('c',); g=lambda x:('g',x); f=lambda x,y,z:('f',x,y,z)
@memo
def le(s,t):
    if s==C: return True
    if t==C: return False
    if any(le(s,x) for x in t[1:]): return True
    return s[0]==t[0] and all(le(x,y) for x,y in zip(s[1:],t[1:]))
@memo
def En(a):                       # notation: w^e*n+r = n copies of w^e, then r
    if a==O: return C
    x=En(a[2])
    for _ in range(a[1]): x=f(C,En(a[0]),x)
    return x
MARK=f(C,C,C)
def make(mark=MARK,seed=g(C),cell=C):
    @memo
    def Sm(n,c):
        if not c: return C
        (o,e),r=c[0],c[1:]
        return f(cell,f(mark,Q(n,o),En(e)),Sm(n,r))
    @memo
    def Q(i,u):
        if u==S: return seed
        n,p,q,c=u
        x=f(Q(n,p),Q(n,q),Sm(n,c))
        for _ in range(n-i): x=g(x)
        return x
    return lambda u:Q(0,u)
Q=make()
ctl={'mark = c':make(mark=C),'seed = c':make(seed=C)}
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
NOT=[O,ONE,(O,2,O),om(ONE),add(om(ONE),ONE),(ONE,2,O),om((O,2,O)),om(om(ONE)),add(om(om(ONE)),om(ONE))]
def move(n,p,q,c):               # a reduced move over reduced parts, or None
    c=tuple(sorted(c,key=__import__('functools').cmp_to_key(cT),reverse=True))
    u=(n,p,q,c)
    return u if reduced(u) else None
def up1(u): return u if u==S else (u[0]+1,up1(u[1]),up1(u[2]),tuple((o,up1_e(e)) for o,e in ()) or tuple((up1(o),e) for o,e in u[3]))
def small(rounds,cap):           # all expressions in W_0, from few parts
    W=[S]
    for r in range(rounds):
        new=set(W)
        P=W[:cap]
        for p in P:
            for q in P:
                for k in range(3):
                    for os in itertools.combinations_with_replacement(P,k):
                        for es in itertools.product(NOT[:3] if k<2 else NOT[:2],repeat=k):
                            u=move(0,p,q,list(zip(os,es)))
                            if u: new.add(u); new.add(up1(u))
        W=sorted(new,key=lambda u:len(str(u)))
    return W
def rnd(n,d):
    while True:
        m=n+random.choice([0,0,0,1,1,2])
        if d==0 or random.random()<.15: return S
        c=[(rnd(m,d-1),random.choice(NOT)) for _ in range(random.choice([0,1,1,2,2,3]))]
        u=move(m,rnd(m,d-1),rnd(m,d-1),c)
        if u: return u
def near(u,n=0):                 # change a small thing somewhere
    if u==S or random.random()<.2: return rnd(n,1)
    m,p,q,c=u; k=random.randrange(6)
    c=list(c)
    if k==0: p=near(p,m)
    elif k==1: q=near(q,m)
    elif k==2 and c: i=random.randrange(len(c)); c[i]=(near(c[i][0],m),c[i][1])
    elif k==3 and c: i=random.randrange(len(c)); c[i]=(c[i][0],random.choice(NOT))
    elif k==4: c.append((random.choice([p,q,rnd(m,1),u]),random.choice(NOT)))
    elif c: c.pop(random.randrange(len(c)))
    return move(m,p,q,c) or u
def run(Q,pairs):
    a=b=0; bad=None
    for u,v in pairs:
        if le(Q(u),Q(v)):
            a+=1
            if cmpE(u,v)>0: b+=1; bad=bad or (u,v)
    return a,b,bad
if __name__=='__main__':
    W=small(2,9)
    assert all(reduced(u) and printable(0,u) for u in W)
    assert len(set(map(Q,W)))==len(W)
    W2=W[:1500]
    for u in random.sample(W,min(len(W),60)): assert ev(real(0,u),0)==u, u
    print('small expressions',len(W),'used',len(W2))
    P=[(u,v) for u in W2 for v in W2]
    print('all pairs',len(P),'embedded, false:',run(Q,P)[:2],flush=True)
    R=[rnd(0,3) for _ in range(3000)]
    P2=[(near(u),u) for u in R for _ in range(8)]+[(u,near(u)) for u in R for _ in range(8)]+[(near(near(u)),near(u)) for u in R for _ in range(8)]
    print('changed pairs',len(P2),'embedded, false:',run(Q,P2),flush=True)
    for k,X in ctl.items():
        print('control',k,run(X,P)[:2],run(X,P2)[:2],flush=True)
