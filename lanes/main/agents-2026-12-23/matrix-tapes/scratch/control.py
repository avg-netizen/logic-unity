"""1. control: does a tape strictly below f(A) represent some B >= A?  2. chains: A, A[n1], A[n1][n2], ... each found below the tape found before"""
import sys,random,time; sys.path.insert(0,'.')
from walk import *
rng=random.Random(9)
st=sorted({A for n in range(1,5) for A in standard(2,n)}); small=[A for A in st if len(A)<=3]
def ctl(A,sec):
    f=build(A); Bs=[(B_,shape(B_)) for B_ in st if B_>=A]; t0=time.time(); seen=set()
    while time.time()-t0<sec:
        p=f
        for k in range(300):
            p=call(p,rng.choice((0,1,1,2)))
            if p is None or len(p[0])>60: break
            if p in seen: continue
            seen.add(p)
            for B_,s in Bs:
                if len(p[0])>=3+len(B_) and represents(p,B_,s): return len(seen),B_,p
            if time.time()-t0>sec: break
    return len(seen),None,None
if sys.argv[1]=='control':
    for A in small:
        n,b,p=ctl(A,float(sys.argv[2])); print(ms(A),'tapes below',n,'none' if b is None else 'represents '+ms(b)+' : '+sh(p)[:300],flush=True)
else:
    t0=time.time(); ok=0;stop=[]
    while time.time()-t0<float(sys.argv[2]):
        A=rng.choice([A for A in st if len(A)>=3]); T_=build(A); ch=[A]
        for _ in range(6):
            n=rng.choice((0,1,1)); C=expand(A,n)
            if not C or len(C)>12: break
            if n==0 or C==A[:-1]:
                s=shape(C); q=next(((T_[0][:c],T_[1][:c]) for c in range(len(T_[0])-1,3,-1) if represents((T_[0][:c],T_[1][:c]),C,s)),None)
            else:
                r=walk(A,n,20,start=T_,rng=rng); q=r and r[0]
            if q is None: stop.append((ch,n,len(T_[0]))); break
            ok+=1; A=C;T_=q;ch.append(A)
    print('steps found',ok,'stopped',len(stop))
    for ch,n,l in stop[:8]: print('  ',' > '.join(map(ms,ch)),'| n',n,'tape rows',l)
