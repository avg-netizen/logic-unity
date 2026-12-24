import sys
from inv import *
def tg(t): return t[1] if len(t)==4 else t[2]
def A(p,lo,order,five):
    for i0,r in enumerate(p):
        if len(r)!=5: continue
        i=i0+1; q=r[1]; R={r[2]}; ch=True
        while ch:
            ch=False
            for j,t in enumerate(p):
                if len(t)==3 or (len(t)==5 and not five): continue
                if order and j<i0 : continue
                if t[0] in R and tg(t) not in R and (not lo or t[1]<=i):
                    R.add(tg(t)); ch=True
        if any(p[y-1][-3]>q for y in R): return False
    return True
V={'lo both':(1,0,1),'nolo both':(0,0,1),'lo after':(1,1,1),'lo both no5':(1,0,0)}
N=int(sys.argv[1])
for name,o in V.items():
    I=lambda p:all(len(s)<=5 for s in p) and A(p,*o)
    lev=[base]; out=[]; ex=[]
    for n in range(3,N+1):
        lev=[p+(r,) for p in lev for r in rows_at(n) if I(p+(r,))]
        bad=[p for p in lev if not I(nxt(p))]
        if bad and not ex: ex=[(b[2:],nxt(b)[2:]) for b in bad[:3]]
        out.append((len(lev),len(bad)))
    p=base+((0,1,2,3,4),(2,4,5)); k=0
    while k<450 and I(p): p=nxt(p);k+=1
    print(name,out,"run",k,*ex,sep="\n   ")
