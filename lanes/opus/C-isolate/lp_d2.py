"""d = 2 (states 0, i=1, L=2), kind (B) at i: diag f=phi, 0=psi, t=1=2=<=>=0 (markers normalized).
For fixed (phi, psi, row-out r), all constraints are linear in (column-in c, corner e).
Maximize each through-i (0,L) contribution Q_r subject to weak orientation.  Q_r > 0 means
isolating i breaks weak orientation at (0,L) (since in d=2 every (0,L) gap is 0 or the example is strict)."""
import numpy as np, itertools, sys
from scipy.optimize import linprog
from common_iso import full_check
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
best = None
for trial in range(4000):
    phi = rng.choice([1.0, rng.uniform(0,1.5)]); psi = rng.uniform(0,2)
    r = {s: (rng.uniform(0,2) if rng.random()<0.7 else 0.0) for s in ['0','1','2','f','t','R']}
    # row-out constraints at (i,L)
    ok = (phi*r['0']+r['f'] >= psi*r['f']+r['0']-1e-12 and phi*r['1']+r['f'] >= psi*r['t']+r['0']-1e-12
          and phi*r['2'] >= r['1']-1e-12 and r['t'] >= r['1']-1e-12 and r['t'] >= r['2']-1e-12
          and phi*r['R']+r['f'] >= r['R']-1e-12)
    if not ok: continue
    res = full_check(phi, psi, r)
    if res is None: continue
    val, sol = res
    if best is None or val > best[0]:
        best = (val, phi, psi, r, sol); print(trial, val, phi, psi, r, sol, flush=True)
