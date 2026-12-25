from m5 import *
import m5
def way(X,x):
    s=[x]
    while s[-1]>0: s.append(q(X,s[-1]))
    return s
def more(X,r):
    l,a,mk=X[r-1]; m=len(a)
    for b in mk:
        i=a.index(b); bp=a[i+1]; t=tr(X,X[r-1],b)
        if bp<r:
            if q(X,bp)!=b: note('M7 q',X,(r,b,bp)); continue
            if b not in X[bp-1][2]: note('M7 mark',X,(r,b,bp)); continue
            lz,az,_=X[bp-1]; s=az[az.index(b)-lz]
            if s not in t[1:]: note('M7 source',X,(r,b,bp,s,t))
            else: st['M7 source '+('theta' if s==t[-1] else 'inner')]+=1
def copyev(X):
    n=len(X); C=X[-1]; p=piv(C)
    if p<1: return
    a=C[1]
    for y in range(p,n+1):
        if p not in way(X,y): note('N',X,(n,y))
    for r in range(p,n+1):
        R=X[r-1]
        for b in R[2]:
            t=tr(X,R,b)
            if t is None or t[-2]>=p: continue
            i0=next(i for i,x in enumerate(t) if x<p); y=t[i0]
            if y<a[0]: st['b1']+=1; kept=True
            else:
                x=R[1][R[1].index(b)-R[0]+1]
                B=a[a.index(y)+C[0]]; kept=x<a[0] and B in C[2]
                st['b2 '+('kept' if kept else 'dropped: '+('x>=a1 ' if x>=a[0] else '')+('B no mark' if B not in C[2] else ''))]+=1
                if not kept: continue
                for e in range(i0,len(t)-1):
                    note('b2 kept, lim(t_e)%sa1, e%s'%('<' if lim(X,t[e])<a[0] else '>=','=last' if e==len(t)-2 else '<last'),X,(n,r,b,t,e))
                for i in range(0,len(t)-2):
                    w,v=t[i],t[i+1]
                    if i+1<=i0 or i0==0 and i==0:
                        z=lim(X,w); lz,az,_=X[z-1]; s=az[az.index(v)-lz]; e=t.index(s)-1
                        if e>=i0 and i+1<=i0: st['b2 kept, needed: lim(t_e)<a1 is %s, e%s'%(lim(X,t[e])<a[0],'=last' if e==len(t)-2 else '<last')]+=1
if __name__=='__main__':
    rng=random.Random(int(sys.argv[1])); t0=time.time(); cap=int(sys.argv[3])
    pool=[rd(DD)]
    while time.time()-t0<float(sys.argv[2]):
        X=rng.choice(pool)
        for k in range(100):
            if len(X)<=3: break
            if piv(X[-1])<1: X=X[:-1]; continue
            if rng.random()<.25: X=X[:max(4,len(X)-rng.randint(1,4))]
            if piv(X[-1])<1: continue
            if rng.random()<.3: copyev(X)
            Y=expandX(X,1)
            if len(Y)>cap: Y=Y[:rng.randint(max(4,len(X)-3),min(len(Y),cap))]
            n0=len(X); X=Y; st['calls']+=1; big=0
            for r in range(max(4,n0),len(X)+1):
                more(X,r)
                for b in X[r-1][2]:
                    t=tr(X,X[r-1],b)
                    if t and len(t)>3: big=1
            if big and len(pool)<3000: pool.append(X)
            elif big: pool[rng.randrange(3000)]=X
    for k in sorted(st): print(k,st[k])
    for k,(X,o) in ex.items(): print('--',k,o,shX(X[3:])[:900])
