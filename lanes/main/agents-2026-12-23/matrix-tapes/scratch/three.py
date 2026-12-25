"""which one row t after the image of (0,0)(1,1) (rows n4 e5 R6) or after a longer prefix leads below itself to images of the diagonals (0,0)(1,1)...(k,k)?"""
import sys,random,time,itertools; sys.path.insert(0,'.')
from rep import *
rng=random.Random(2); diag=[tuple((i,i) for i in range(k+1)) for k in range(9)]; sh_=[shape(d) for d in diag]
def best(t,sec,cap=60):
    t0=time.time(); b=0; end=False; undefd=False
    while time.time()-t0<sec:
        p=t
        for k in range(400):
            p=call(p,rng.choice((0,1,1,2)))
            if p is None or len(p[0])>cap: break
            while b<8 and len(p[0])>=5+2*b and represents(p,diag[b+1],sh_[b+1]): b+=1
            if time.time()-t0>sec: break
    return b
pre=build(diag[int(sys.argv[1])]); sec=float(sys.argv[2]); i=len(pre[0])+1; res=[]
for k in range(1,i):
    for q in itertools.combinations(range(i),k):
        n=k+2
        for l in ([n//2] if n%2 else ([1] if n==4 else [n//2-1,n//2])):
            t=(pre[0]+(q+(i,i+1),),pre[1]+(l,))
            if B.copied(t) is None: continue
            b=best(t,sec); res.append((b,q+(i,i+1),l))
res.sort(key=lambda x:-x[0]); import collections
print('prefix',sh(pre),'rows tried',len(res),'largest k:',collections.Counter(r[0] for r in res))
for r in res[:14]: print('  ',r)
