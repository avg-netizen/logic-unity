"""EXECUTED probe (local search, not evidence of absence): dimension 3, a kind-(A) state i
with f_i = 0 and t_i = T (argv) -- the cells left open by the edge theorems
(state 1: t_1 <= 1; state 2: t_2 > 1 or 2_2 <= 1).  Reuses the predecessor's
lanes/opus/C-diagonal/live_probe.py machinery (SLSQP, entries in [0,3])."""
import sys, numpy as np
sys.path.insert(0, '/home/other/storage/projects/palace2/projects/logic-unity/lanes/opus/C-diagonal')
import live_probe as lp
from scipy.optimize import minimize

def run(d, i, T, seed, iters):
    n, idx = lp.setup(d)
    rng = np.random.default_rng(seed)
    pos = {k: j for j, k in enumerate(idx)}
    def cons_vec(x):
        M = lp.mats(x, n, idx)
        out = []
        for _, l, r in lp.RULES:
            D = lp.ev(M, l) - lp.ev(M, r)
            out.extend(D[np.triu_indices(n)])
        return np.array(out)
    lo = np.zeros(len(idx)); hi = np.full(len(idx), 3.0)
    for s in lp.SY: lo[pos[(s, 0, 0)]] = 1.0
    lo[pos[('f', i, i)]] = hi[pos[('f', i, i)]] = 0.0
    lo[pos[('t', i, i)]] = hi[pos[('t', i, i)]] = T
    def live(x):
        M = lp.mats(x, n, idx)
        S = sum(M[s] for s in ['0', '1', '2', 'f', 't'])
        l = M['L'][0, :].copy(); l[0] = 1.0
        r = M['R'][:, n - 1].copy()
        K = np.eye(n) + S + S @ S
        return min((l @ K)[i], (K @ r)[i])
    best = None
    for _ in range(iters):
        x0 = rng.uniform(lo, np.maximum(lo, hi * rng.uniform(0.1, 1)))
        res = minimize(lambda x: -live(x), x0, method='SLSQP', bounds=list(zip(lo, hi)),
                       constraints=[{'type': 'ineq', 'fun': cons_vec}], options={'maxiter': 300})
        if res.success and cons_vec(res.x).min() > -1e-8:
            v = live(res.x)
            if best is None or v > best[0]:
                best = (v, res.x)
    return best

if __name__ == '__main__':
    for (i, T) in [(1, 0.5), (1, 1.0), (2, 0.5), (2, 2.0)]:
        b = run(3, i, T, 0, int(sys.argv[1]) if len(sys.argv) > 1 else 30)
        print(f'i={i} t_i={T}: ', 'no feasible point' if b is None else f'max liveness {b[0]:.3g}', flush=True)
