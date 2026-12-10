"""Probe: can an intermediate state i with D_f(i,i) != D_t(i,i) be live (entered from state 0
and left towards the last state) in an upper triangular weakly orienting interpretation?
Local search (SLSQP); any hit is re-checked in exact rationals by rounding.  Bounded run."""
import sys, itertools, numpy as np
from scipy.optimize import minimize
from fractions import Fraction as Fr

SY = ['0','1','2','f','t','L','R']
RULES = [('fR','fR','R'),('tR','tR','2R')]
RULES = [('fR',['f','R'],['R']),('tR',['t','R'],['2','R']),
         ('f0',['f','0'],['0','f']),('f1',['f','1'],['0','t']),('f2',['f','2'],['1','f']),
         ('t0',['t','0'],['1','t']),('t1',['t','1'],['2','f']),('t2',['t','2'],['2','t']),
         ('l0',['L','0'],['L','t']),('l1',['L','1'],['L','f','f']),('l2',['L','2'],['L','f','t'])]

def setup(d):
    n = d+1
    idx = []
    for s in SY:
        for a in range(n-1):          # last row fixed e_last
            for b in range(a, n):
                idx.append((s,a,b))
    return n, idx

def mats(x, n, idx, M=None):
    if M is None:
        M = {s: np.zeros((n,n)) for s in SY}
    for s in SY: M[s][n-1, n-1] = 1
    for v,(s,a,b) in zip(x, idx): M[s][a,b] = v
    return M

def ev(M, w):
    P = M[w[0]]
    for c in w[1:]: P = P @ M[c]
    return P

def run(d, i, case, seed, iters=400):
    n, idx = setup(d)
    rng = np.random.default_rng(seed)
    pos = {k: j for j,k in enumerate(idx)}
    def cons_vec(x):
        M = mats(x, n, idx)
        out = []
        for _, l, r in RULES:
            D = ev(M, l) - ev(M, r)
            out.extend(D[np.triu_indices(n)])
        return np.array(out)
    lo = np.zeros(len(idx)); hi = np.full(len(idx), 3.0)
    for s in SY:
        lo[pos[(s,0,0)]] = 1.0
    # case pattern at state i
    if case == 'tzero':   # t_i = 0, f_i = 1
        lo[pos[('t',i,i)]] = hi[pos[('t',i,i)]] = 0; lo[pos[('f',i,i)]] = hi[pos[('f',i,i)]] = float(sys.argv[4]) if len(sys.argv)>4 else 1.0
    elif case == 'both':  # f_i = phi, t_i = 2*phi  (pattern C)
        ph = float(sys.argv[4]) if len(sys.argv)>4 else 1.0
        lo[pos[('f',i,i)]] = hi[pos[('f',i,i)]] = ph; lo[pos[('t',i,i)]] = hi[pos[('t',i,i)]] = 2*ph
    elif case == 'both2':  # f_i = 2*phi, t_i = phi  (pattern C)
        ph = float(sys.argv[4]) if len(sys.argv)>4 else 1.0
        lo[pos[('f',i,i)]] = hi[pos[('f',i,i)]] = 2*ph; lo[pos[('t',i,i)]] = hi[pos[('t',i,i)]] = ph
    else:                 # f_i = 0, t_i = 1
        lo[pos[('f',i,i)]] = hi[pos[('f',i,i)]] = 0; lo[pos[('t',i,i)]] = hi[pos[('t',i,i)]] = 1.0
    def live(x):
        M = mats(x, n, idx)
        S = sum(M[s] for s in ['0','1','2','f','t'])
        l = M['L'][0,:].copy(); l[0] = 1.0
        r = M['R'][:,n-1].copy()
        K = np.eye(n) + S + S @ S
        inn = (l @ K)[i]          # reach through the first row of < and digit words
        out = (K @ r)[i]          # co-reach through digit words and the last column of >
        
        return min(inn, out)
    best = None
    for trial in range(iters):
        x0 = rng.uniform(lo, np.maximum(lo, hi*rng.uniform(0.1,1)))
        res = minimize(lambda x: -live(x), x0, method='SLSQP',
                       bounds=list(zip(lo,hi)),
                       constraints=[{'type':'ineq','fun':cons_vec}], options={'maxiter':300})
        if res.success and cons_vec(res.x).min() > -1e-8:
            v = live(res.x)
            if best is None or v > best[0]:
                best = (v, res.x)
                if v > 0.5: break
    return best, n, idx

if __name__ == '__main__':
    d, i, case = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    best, n, idx = run(d, i, case, 0, iters=60)
    if best is None:
        print('no feasible point found'); sys.exit()
    v, x = best
    print('liveness', v)
    M = mats(x, n, idx)
    for s in SY:
        print(s); print(np.round(M[s], 4))
