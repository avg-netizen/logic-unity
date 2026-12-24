import sys
from inv import *
def tg(t): return t[1] if len(t)==4 else t[2]
def A(p,both,lo,hi):
    F=[(i+1,r) for i,r in enumerate(p) if len(r)==5]
    for j,t in enumerate(p):
        if len(t)==3: continue
        for i,r in F:
            if t[0]!=r[2]: continue
            if not both and i>j: continue
            if lo and not t[1]<=i: continue
            if hi and not i<t[-2 if len(t)==4 else -3]: continue
            if p[tg(t)-1][-3]>r[1]: return False
    return True
V={'after':(0,0,0),'both':(1,0,0),'after,lo':(0,1,0),'after,hi':(0,0,1),'both,lo':(1,1,0),'both,hi':(1,0,1)}
N=int(sys.argv[1])
for name,o in V.items():
    I=lambda p:all(len(s)<=5 for s in p) and complete(p) and A(p,*o)
    lev=[base]; out=[]; ex=None
    for n in range(3,N+1):
        lev=[p+(r,) for p in lev for r in rows_at(n) if I(p+(r,))]
        bad=[p for p in lev if not I(nxt(p))]
        if bad and not ex: ex=(bad[0][2:],nxt(bad[0])[2:])
        out.append((len(lev),len(bad)))
    p=base+((0,1,2,3,4),(2,4,5)); k=0
    while k<450 and I(p): p=nxt(p);k+=1
    print(name,out,"run",k,ex)
