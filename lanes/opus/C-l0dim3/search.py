import numpy as np, sys
from scipy.optimize import minimize
S=['f','t','d0','d1','d2','L','R']
lhs={'fR':['f','R'],'tR':['t','R'],'f0':['f','d0'],'f1':['f','d1'],'f2':['f','d2'],
 't0':['t','d0'],'t1':['t','d1'],'t2':['t','d2'],'l0':['L','d0'],'l1':['L','d1'],'l2':['L','d2']}
rhs={'fR':['R'],'tR':['d2','R'],'f0':['d0','f'],'f1':['d0','t'],'f2':['d1','f'],
 't0':['d1','t'],'t1':['d2','f'],'t2':['d2','t'],'l0':['L','t'],'l1':['L','f','f'],'l2':['L','f','t']}
idx=[(i,j) for i in range(3) for j in range(i,4)]
fixed0={('t',2,2),('d1',2,2),('d2',2,2)}
def mats(x):
    M={};k=0
    for s in S:
        A=np.zeros((4,4));A[3,3]=1
        for (i,j) in idx:
            A[i,j]=x[k];k+=1
        M[s]=A
    return M
def ev(M,w):
    A=np.eye(4)
    for s in w:A=A@M[s]
    return A
def cons(x):
    M=mats(x);c=[]
    for r in lhs:
        D=ev(M,lhs[r])-ev(M,rhs[r])
        c+=[D[i,j] for i in range(4) for j in range(i,4)]
    for s in S:c.append(M[s][0,0]-1)
    c.append(M['L'][0,2]-1)  # normalise lmark(0,2)>=1 (scale-free in that row? only >0 needed)
    return np.array(c)
def eqs(x):
    M=mats(x);return np.array([M[s][i,j] for (s,i,j) in fixed0])
n=7*len(idx)
targets={'tt2_j1':lambda M:M['d2'][0,1]-M['t'][0,1],'tt2_j2':lambda M:M['d2'][0,2]-M['t'][0,2],
 'mid':lambda M:M['L'][0,1]*((M['f']@M['t'])[1,3]-M['d2'][1,3])}
extra=sys.argv[2:]
name=sys.argv[1]
rng=np.random.default_rng(1)
best=None
for trial in range(300):
    x0=rng.uniform(0,3,n)
    cs=[{'type':'ineq','fun':cons},{'type':'eq','fun':eqs}]
    if name=='mid': cs.append({'type':'ineq','fun':lambda x:mats(x)['L'][0,1]-1})
    res=minimize(lambda x:targets[name](mats(x)),x0,method='SLSQP',bounds=[(0,10)]*n,constraints=cs,options={'maxiter':500})
    if res.success and cons(res.x).min()>-1e-9 and abs(eqs(res.x)).max()<1e-9:
        v=res.fun
        if best is None or v<best[0]: best=(v,res.x)
        if v< -1e-3: break
print(name,'best',best[0] if best else None)
if best:
    M=mats(best[1])
    np.set_printoptions(precision=4,suppress=True)
    for s in S: print(s);print(M[s])
    np.save('/tmp/claude-1002/s/457059929543/scratchpad/'+name+'.npy',best[1])
