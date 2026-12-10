"""Variant: state 3 equal-diagonal (f=t=x, 0=1=2=y); states 1,2 kind (B).
d = 4: try to make every live kind-(B) state non-isolable.  States 1,2,3 kind (B) (f=1,
t=1=2=0, 0=psi_k), chain 0(1,2)=0(2,3)=1.  Alternating LP (altlp.step) minimizing the isolated
gap of state I at a target; afterwards check isolation of each of 1,2,3.  Usage: chain_d4.py seed"""
import sys, numpy as np
seed=sys.argv[1]
sys.argv=['altlp.py','4','2',seed,'all','0']
exec(open('altlp.py').read())
res=[]
for trial in range(300):
    F={}
    for k in (1,2):
        psi=float(rng.choice([0,1,2,3]))
        for s,v in zip('012ft',[psi,0,0,1,0]): F[(s,k,k)]=v
    x=float(rng.choice([0,1])); y=float(rng.choice([0,1,2]))
    for s,v in zip('012ft',[y,y,y,x,x]): F[(s,3,3)]=v
    for (j,k) in [(1,2),(1,3),(2,3)]:
        for s in '012ft': F[(s,j,k)]=0.0
    F[('0',1,2)]=1.0; F[('0',2,3)]=float(rng.choice([0,1]))
    for (j,k) in [(1,3)]: F[(rng.choice(list('0f')),j,k)]=float(rng.choice([0,1]))
    tgts=[(5,0,3),(8,0,3),(5,0,2),(8,0,2)]
    I=int(rng.choice([1,2])); tgt=tgts[rng.integers(4)] if rng.random()<0.5 else (int(rng.integers(11)),int(rng.choice([0,1])),4)
    if tgt[1]==I: continue
    if tgt[2]==I: continue
    globals()['I']=I
    a=np.zeros(len(Aslots)); b=np.zeros(len(Bslots)); val=None
    for it in range(10):
        s=step(F,a,b,'A',tgt)
        if s is None: break
        a,_=s
        s=step(F,a,b,'B',tgt)
        if s is None: break
        b,val=s
    if val is None: continue
    M=build(F,a,b)
    if gaps(M).min()< -1e-9: continue
    fails=[i for i in (1,2,3) if gaps(isolate(M,i)).min()< -1e-7]
    res.append(tuple(fails))
    if len(fails)>=2: print(trial,'fails',fails,flush=True); np.save(f'chaineq3_s{seed}_{trial}.npy',{'F':F,'a':a,'b':b},allow_pickle=True)
from collections import Counter
print('feasible',len(res),Counter(res))
