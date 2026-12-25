"""laws on marks of finished diagrams X (E(X,1) and cuts from D): every mark is a target; M3 with equality; M5; and what copying does to them"""
import sys,random,collections,time
sys.dont_write_bytecode=True
sys.path.insert(0,'/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/matrix-tapes/scratch')
from iblp import *
st=collections.Counter(); ex={}
def note(k,X,o):
    st[k]+=1
    if k not in ex or len(X)<len(ex[k][0]): ex[k]=(X,o)
def q(X,x): return X[x-1][1][-2]
def lim(X,x): l,a,_=X[x-1]; return a[len(a)-l]
def chk(X,r):
    l,a,mk=X[r-1]; m=len(a)
    for b in mk:
        if b not in a: note('mark is no point',X,(r,b)); continue
        k=a.index(b)
        if k<l: note('mark is no target',X,(r,b)); continue
        th=a[k-l]; x=a[k-l+1]; t=tr(X,(l,a,mk),b)
        if t is None: note('no trace',X,(r,b)); continue
        st['marks, trace %d'%len(t)]+=1
        if lim(X,t[-2])!=x: note('M3= fails',X,(r,b,t,x))
        for i in range(len(t)-2):
            w,v=t[i],t[i+1]
            if len(X[w-1][1])!=2*X[w-1][0]-1: note('trace row not short',X,(r,b,t,w))
            z=lim(X,w)
            if q(X,z)!=v: note('M5 q',X,(r,b,t,w,z)); continue
            if v not in X[z-1][2]: note('M5 mark',X,(r,b,t,w,z)); continue
            lz,az,_=X[z-1]; s=az[az.index(v)-lz]
            if s not in t[i+2:]: note('M5 source',X,(r,b,t,w,z,s))
            else: st['M5 source '+('theta' if s==t[-1] else 'inner')]+=1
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
            Y=expandX(X,1)
            if Y is None: note('undef',X,()); break
            if len(Y)>cap: Y=Y[:rng.randint(max(4,len(X)-3),min(len(Y),cap))]
            n0=len(X); X=Y; st['calls']+=1; big=0
            for r in range(max(4,n0),len(X)+1):
                chk(X,r)
                for b in X[r-1][2]:
                    t=tr(X,X[r-1],b)
                    if t and len(t)>3: big=1
            if big and len(pool)<3000: pool.append(X)
            elif big: pool[rng.randrange(3000)]=X
    print(dict(st))
    for k,(X,o) in ex.items(): print('--',k,o,shX(X[3:])[:1500])
