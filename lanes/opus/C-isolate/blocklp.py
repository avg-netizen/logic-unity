"""Block-coordinate LP search for a counterexample to LU-C-C5 (isolation of a live kind-(B)
state i).  Upper triangular, dim d, first entries 1, markers normalized (< only row 0, >
only column L).  Diagonals of the middle states are fixed per run (state i kind (B):
t=1=2=0, f=phi, 0=psi; others kind (B) or equal-diagonal f=t=x, 0=1=2=y).  Off-diagonal
entries split into blocks: row 0, each middle row j (columns j<k<L), column L.  No product
of a rule word uses two entries of one block, so every rule entry is affine in each block
given the others: each block step is an LP.  All intermediate states are forced live
(one-letter entry from 0 and one-letter exit to L, each summing to >= 1), so no trimming is
needed.  Objective: minimize the gap of the isolated interpretation at a target entry.
Usage: blocklp.py d i seed [ntrials]"""
import numpy as np, sys
from scipy.optimize import linprog
SY = ['0','1','2','f','t','L','R']
RULES = [('fR',['f','R'],['R']),('tR',['t','R'],['2','R']),
         ('f0',['f','0'],['0','f']),('f1',['f','1'],['0','t']),('f2',['f','2'],['1','f']),
         ('t0',['t','0'],['1','t']),('t1',['t','1'],['2','f']),('t2',['t','2'],['2','t']),
         ('l0',['L','0'],['L','t']),('l1',['L','1'],['L','f','f']),('l2',['L','2'],['L','f','t'])]
d=int(sys.argv[1]); I=int(sys.argv[2]); seed=int(sys.argv[3]); NT=int(sys.argv[4]) if len(sys.argv)>4 else 300
rng=np.random.default_rng(seed); n=d+1; Lst=d
def ev(M,w):
    P=M[w[0]]
    for c in w[1:]: P=P@M[c]
    return P
def gaps(M): return np.array([ev(M,l)-ev(M,r) for _,l,r in RULES])
def isolate(M,i):
    N={}
    for s in SY:
        A=M[s].copy(); A[i,:]=0; A[:,i]=0; N[s]=A
    return N
blocks=[[(s,0,k) for s in SY for k in range(1,Lst) if s!='R']]
for j in range(1,Lst):
    blk=[(s,j,k) for s in '012ft' for k in range(j+1,Lst)]
    if blk: blocks.append(blk)
blocks.append([(s,k,Lst) for s in SY for k in range(1,Lst) if s!='L']+[(s,0,Lst) for s in SY])
def diag_sample():
    F={}
    for k in range(1,Lst):
        if k==I or rng.random()<0.35:
            phi=rng.choice([1.0,1.0,rng.uniform(0.2,1.5)]); psi=rng.choice([0.0,1.0,rng.uniform(0,3)])
            D={'f':phi,'0':psi,'t':0.0,'1':0.0,'2':0.0}
        else:
            x=rng.choice([0.0,1.0,rng.uniform(0,2)]); y=rng.choice([0.0,1.0,rng.uniform(0,2)])
            D={'f':x,'t':x,'0':y,'1':y,'2':y}
        for s in '012ft': F[(s,k,k)]=D[s]
    return F
def build(F,X):
    M={s:np.zeros((n,n)) for s in SY}
    for s in SY: M[s][0,0]=1; M[s][Lst,Lst]=1
    for (s,k,l),v in F.items(): M[s][k,l]=v
    for blk,x in zip(blocks,X):
        for (s,k,l),v in zip(blk,x): M[s][k,l]=v
    return M
def step(F,X,bi,tgt):
    blk=blocks[bi]; m=len(blk)
    def fG(x,iso):
        Y=list(X); Y[bi]=x; M=build(F,Y)
        return gaps(isolate(M,I) if iso else M).ravel()
    g0=fG(np.zeros(m),0); t0=fG(np.zeros(m),1)
    Gm=np.array([fG(np.eye(m)[k],0)-g0 for k in range(m)]).T
    Tm=np.array([fG(np.eye(m)[k],1)-t0 for k in range(m)]).T
    idx=np.ravel_multi_index(tgt,(len(RULES),n,n))
    rows=[-Gm]; rhs=[g0]
    if bi==0 or bi==len(blocks)-1:
        for K in [k for k in range(1,Lst) if k in (I,tgt[1],tgt[2])]:
            if bi==0: v=np.array([1.0 if (k==K) else 0 for (s,_,k) in blk])
            else: v=np.array([1.0 if (k==K and s!='L') else 0 for (s,k,_) in blk])
            rows.append(-v[None,:]); rhs.append([-1.0])
    res=linprog(Tm[idx]+1e-3,A_ub=np.vstack(rows),b_ub=np.concatenate([np.ravel(r) for r in rhs]),bounds=[(0,4)]*m,method='highs')
    if res.status!=0: return None
    return res.x, t0[idx]+res.fun
best=-1; none=0
for trial in range(NT):
    F=diag_sample(); X=[np.zeros(len(b)) for b in blocks]
    r=rng.integers(len(RULES)); aa=rng.choice([0]+[k for k in range(1,Lst) if k!=I]); bb=rng.choice([k for k in range(aa+1,n) if k!=I])
    tgt=(r,aa,bb); val=None; ok=True
    for it in range(10):
        order=[0]+list(range(1,len(blocks)-1))+[len(blocks)-1]
        for bi in order:
            s=step(F,X,bi,tgt)
            if s is None: ok=False; break
            X[bi],v=s
        if not ok: break
        val=v
    if not ok and val is None: none+=1
    if val is not None and -val>best:
        best=-val; print(trial,'viol',-val,RULES[r][0],(aa,bb),flush=True)
        np.save(f'blk_d{d}_i{I}_s{seed}.npy',{'F':F,'X':X,'tgt':tgt,'blocks':blocks},allow_pickle=True)
print('infeasible',none,'of',NT)
