"""Alternating-LP search for a counterexample to LU-C-C5 (isolation of a live kind-(B) state).
Upper triangular, dimension d, first entries 1, markers normalized (< only row 0, > only column L).
Fixed per run: the diagonals of states 1..d-1 (state i kind (B): t=1=2=<=0) and the entries
(j,k), 1<=j<k<=d-1.  Block A = row 0 entries (0,k), k>=1; block B = column-L entries (k,L), 1<=k<=d-1.
Every rule entry is affine in A for fixed B and affine in B for fixed A, so each half-step is an LP.
Objective: maximize the violation -G'_r(a,b) of the isolated interpretation at a chosen entry.
Usage: altlp.py d i seed"""
import numpy as np, sys
from scipy.optimize import linprog
SY = ['0','1','2','f','t','L','R']
RULES = [('fR',['f','R'],['R']),('tR',['t','R'],['2','R']),
         ('f0',['f','0'],['0','f']),('f1',['f','1'],['0','t']),('f2',['f','2'],['1','f']),
         ('t0',['t','0'],['1','t']),('t1',['t','1'],['2','f']),('t2',['t','2'],['2','t']),
         ('l0',['L','0'],['L','t']),('l1',['L','1'],['L','f','f']),('l2',['L','2'],['L','f','t'])]
d = int(sys.argv[1]); I = int(sys.argv[2]); seed = int(sys.argv[3])
rng = np.random.default_rng(seed)
ALL = len(sys.argv)>4
LIVE = list(range(1,d)) if ALL else [I]; n = d+1; Lst = d
def ev(M,w):
    P = M[w[0]]
    for c in w[1:]: P = P @ M[c]
    return P
def gaps(M): return np.array([ev(M,l)-ev(M,r) for _,l,r in RULES])
def isolate(M,i):
    N={}
    for s in SY:
        A=M[s].copy(); A[i,:]=0; A[:,i]=0; N[s]=A
    return N
# variable slots
Aslots = [(s,0,k) for s in SY for k in range(1,n) if not (s=='R' and k!=Lst)]
Bslots = [(s,k,Lst) for s in SY for k in range(1,Lst) if s!='L']
def base():
    M={s:np.zeros((n,n)) for s in SY}
    for s in SY: M[s][0,0]=1; M[s][Lst,Lst]=1
    return M
import os
STRUCT=os.environ.get('STRUCT')
def fixed_sample():
    F={}
    if STRUCT:   # all middle states kind (B), f=1, psi in {0,1,2}; middle entries sparse small integers
        for k in range(1,Lst):
            psi=float(rng.choice([0,1,2,3]))
            D={'f':1.0,'0':psi,'t':0.0,'1':0.0,'2':0.0}
            if k!=I and rng.random()<0.3:
                x=float(rng.choice([0,1])); y=float(rng.choice([0,1,2])); D={'f':x,'t':x,'0':y,'1':y,'2':y}
            for s in '012ft': F[(s,k,k)]=D[s]
            for s in '012ft':
                for l in range(k+1,Lst): F[(s,k,l)] = float(rng.choice([0,0,0,1,2])) if s in '0f' else (0.0 if rng.random()<0.8 else float(rng.choice([1,2])))
        return F
    for k in range(1,Lst):
        if k==I or rng.random()<0.4:   # kind (B)
            phi=rng.choice([1.0,1.0,rng.uniform(0.2,1.5)]); psi=rng.choice([0.0,1.0,rng.uniform(0,3)])
            D={'f':phi,'0':psi,'t':0.0,'1':0.0,'2':0.0}
        else:                          # equal-diagonal state
            x=rng.choice([0.0,1.0,rng.uniform(0,2)]); y=rng.choice([0.0,1.0,rng.uniform(0,2)])
            D={'f':x,'t':x,'0':y,'1':y,'2':y}
        for s in '012ft': F[(s,k,k)]=D[s]
        for s in '012ft':
            for l in range(k+1,Lst): F[(s,k,l)] = 0.0 if rng.random()<0.6 else rng.uniform(0,2)
    return F
def build(F,a,b):
    M=base()
    for (s,k,l),v in F.items(): M[s][k,l]=v
    for (s,k,l),v in zip(Aslots,a): M[s][k,l]=v
    for (s,k,l),v in zip(Bslots,b): M[s][k,l]=v
    return M
def affine(fun, x0, slots_n):
    g0 = fun(np.zeros(slots_n)); cols=[]
    for k in range(slots_n):
        e=np.zeros(slots_n); e[k]=1; cols.append((fun(e)-g0).ravel())
    return g0.ravel(), np.array(cols).T
def step(F,a,b,which,target):
    if which=='A':
        fG=lambda x: gaps(build(F,x,b)); fT=lambda x: gaps(isolate(build(F,x,b),I))
        m=len(Aslots); lives=[np.array([1.0 if k==K else 0 for (s,_,k) in Aslots]) for K in LIVE]
    else:
        fG=lambda x: gaps(build(F,a,x)); fT=lambda x: gaps(isolate(build(F,a,x),I))
        m=len(Bslots); lives=[np.array([1.0 if k==K else 0 for (s,k,_) in Bslots]) for K in LIVE]
    g0,Gm=affine(fG,None,m); t0,Tm=affine(fT,None,m)
    r,aa,bb=target; idx=np.ravel_multi_index((r,aa,bb),(len(RULES),n,n))
    c = Tm[idx]  # minimize isolated gap
    Aub=np.vstack([-Gm]+[-l[None,:] for l in lives]); bub=np.r_[g0, -np.ones(len(lives))]
    res=linprog(c,A_ub=Aub,b_ub=bub,bounds=[(0,4)]*m,method='highs')
    if res.status!=0: return None
    return res.x, t0[idx]+res.fun
best=-1
none=0
feas=0
NT=int(sys.argv[5]) if len(sys.argv)>5 else 400
for trial in range(NT):
    F=fixed_sample()
    a=np.zeros(len(Aslots)); b=np.zeros(len(Bslots))
    r=rng.integers(len(RULES)); aa=rng.choice([0]+[k for k in range(1,Lst) if k!=I]); bb=(Lst if os.environ.get('TOPL') else rng.choice([k for k in range(aa+1,n) if k!=I]))
    tgt=(r,aa,bb); val=None
    for it in range(12):
        s=step(F,a,b,'A',tgt)
        if s is None: none+=1; break
        a,_=s
        s=step(F,a,b,'B',tgt)
        if s is None: break
        b,val=s
    if val is not None: feas+=1
    if val is not None and -val>best:
        best=-val; print(trial,'viol',-val,RULES[r][0],(aa,bb),flush=True)
        np.save(f'cand_d{d}_i{I}_s{seed}{"_all" if ALL else ""}.npy',{'F':F,'a':a,'b':b,'tgt':tgt},allow_pickle=True)

print('infeasible-starts',none,'feasible-completed',feas,'max-violation',best)
