"""blocks.py with blocks of types up to w^w^w^w: only check (2), the partial sums."""
import sys,random,time
from blocks import *
p=lambda e:((e,1),)
B=[p(p(W)),p(p(p(W))),add(p(p(p(W))),W),mul(p(p(W)),p(p(W))),(((TWO),3),(ONE,2)),add(p(p(add(W,ONE))),ONE)]
seed,sec=int(sys.argv[1]),float(sys.argv[2]);R=random.Random(seed);t0=time.time();rec=up=low=0;top=()
while time.time()-t0<sec:
    N=rand(R);g=G(N,{x:R.choice(B) for x in BL})
    for X,(s,P) in N.items():
        v=g.typ(X)
        if cmp(v,top)>0:top=v
        if s is None:continue
        rec+=1;q=g.partial(X,7)
        c=lambda f:f[0]==s and f[1:2]==(X,)
        a,b=mx([g.form(f[2:]) for f in P if c(f)]),mx([g.form(f) for f in P if not c(f)])
        up+=any(cmp(x,v)>=0 for x in q)
        if v==mul(b,W) and v!=b and v!=powom(a):low+=cmp(q[-1],mul(b,TWO))<0
        elif v==powom(a):low+=cmp(q[-1],mul(a,a))<0
print('recursive',rec,'too big',up,'too small',low,'greatest type',show(top))
