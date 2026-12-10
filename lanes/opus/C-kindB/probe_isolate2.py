"""EXECUTED probe: in upper triangular weakly orienting interpretations (first entries >= 1,
markers normalized) with a live kind-(B) state i, (mode 'iso') can isolating i (zeroing row
and column i) break weak orientation?  (mode 'phi') can f_i differ from 1?
Local search (SLSQP), bounded; not evidence of absence."""
import sys, numpy as np
from scipy.optimize import minimize
from common import SY, RULES, ev
d, i, mode, seed, iters = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), int(sys.argv[5])
n = d+1; L = n-1
idx = []
for s in SY:
    for a in range(n-1):
        for b in range(a, n):
            if s == 'L' and a not in (0,): continue          # normalized <: only row 0 (and last)
            if s == 'R' and b not in (0, L): continue        # normalized >: only cols 0, last
            idx.append((s,a,b))
pos = {k:j for j,k in enumerate(idx)}
def mats(x):
    M = {s: np.zeros((n,n)) for s in SY}
    for s in SY: M[s][L,L] = 1
    for v,(s,a,b) in zip(x, idx): M[s][a,b] = v
    return M
def iso(M):
    N = {}
    for s in SY:
        A = M[s].copy(); A[i,:] = 0; A[:,i] = 0; N[s] = A
    return N
def cons(M):
    out = []
    for _, l, r in RULES:
        D = ev(M,l)-ev(M,r); out.extend(D[np.triu_indices(n)])
    return np.array(out)
def live(M):
    S = sum(M[s] for s in ['0','1','2','f','t'])
    l = M['L'][0,:].copy(); l[0] = 1
    r = M['R'][:,L].copy(); r[L] = 1
    K = np.eye(n)+S+S@S+S@S@S
    return min((l@K)[i], (K@r)[i])
lo = np.zeros(len(idx)); hi = np.full(len(idx), 3.0)
for s in SY: lo[pos[(s,0,0)]] = 1.0; hi[pos[(s,0,0)]] = 1.0   # first entries are 1 anyway
for s in ['t','1','2','L']:
    if (s,i,i) in pos: lo[pos[(s,i,i)]] = hi[pos[(s,i,i)]] = 0
lo[pos[('f',i,i)]] = 0.05
if mode == 'iso':
    lo[pos[('f',i,i)]] = hi[pos[('f',i,i)]] = 1.0
    def wiso(M):
        S = sum(M[s] for s in ['0','1','2','f','t'])
        l = M['L'][0,:].copy(); l[0] = 1
        r = M['R'][:,L].copy(); r[L] = 1
        K = np.eye(n)+S+S@S+S@S@S
        rv = l@K; cv = K@r
        N = iso(M); out = []
        for _, lw, rw in RULES:
            D = ev(N,lw)-ev(N,rw)
            out.extend((rv[:,None]*D*cv[None,:])[np.triu_indices(n)])
        return np.array(out)
    obj = lambda x: wiso(mats(x)).min()   # isolation gaps weighted by reach(a)*coreach(b)
else:
    sgn = 1 if mode == 'phi_hi' else -1
    obj = lambda x: -sgn*mats(x)['f'][i,i]
rng = np.random.default_rng(seed)
best = None
for tr in range(iters):
    x0 = rng.uniform(lo, np.maximum(lo, hi*rng.uniform(0.1,1)))
    res = minimize(obj, x0, method='SLSQP', bounds=list(zip(lo,hi)),
        constraints=[{'type':'ineq','fun':lambda x: cons(mats(x))},
                     {'type':'ineq','fun':lambda x: live(mats(x))-0.1}], options={'maxiter':400})
    M = mats(res.x)
    if cons(M).min() > -1e-7 and live(M) > 0.1-1e-6:
        v = obj(res.x)
        if best is None or v < best[0]: best = (v, res.x)
print('mode', mode, 'd', d, 'i', i, 'best objective', None if best is None else best[0])
if best is not None:
    M = mats(best[1]); print('f_i', M['f'][i,i], 'live', live(M), 'min weak gap', cons(M).min())
    np.save(f'probe2_{mode}_d{d}_i{i}_s{seed}.npy', best[1])
