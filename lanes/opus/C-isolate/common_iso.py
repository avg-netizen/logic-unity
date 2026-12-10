import numpy as np
from scipy.optimize import linprog
# variables: c_0,c_1,c_2,c_f,c_t,c_L (column-in at (0,i)), e_0,e_1,e_2,e_f,e_t (corner (0,L))
V = ['c0','c1','c2','cf','ct','cL','e0','e1','e2','ef','et']
ix = {v:k for k,v in enumerate(V)}
def vec(d):
    a = np.zeros(len(V))
    for k,v in d.items(): a[ix[k]] += v
    return a
def full_check(phi, psi, r):
    rR=r['R']
    # (0,i) constraints  lhs-rhs >= 0
    C0 = [ {'c0':1,'cf':psi,'cf ':0} , ]
    cons = []
    cons.append(vec({'c0':1-phi,'cf':psi-1}))           # f0
    cons.append(vec({'c1':1,'ct':-1}))                  # f1
    cons.append(vec({'c2':1,'cf':-1,'c1':-phi}))        # f2
    cons.append(vec({'c0':1,'ct':psi-1}))               # t0
    cons.append(vec({'c1':1,'cf':-1,'c2':-phi}))        # t1
    cons.append(vec({'c2':1,'ct':-1}))                  # t2, l2
    cons.append(vec({'c0':1,'cL':psi,'ct':-1}))         # l0
    cons.append(vec({'c1':1,'cf':-1-phi,'cL':-phi*phi}))# l1
    # (0,L) gaps G = Lin + Q >= 0
    G = {}
    G['fR'] = vec({'ef':1,'cf':rR})
    G['tR'] = vec({'et':1,'e2':-1,'ct':rR,'c2':-rR})
    G['f0'] = vec({'cf':r['0'],'c0':-r['f']})
    G['f1'] = vec({'e1':1,'ef':1,'et':-1,'e0':-1,'cf':r['1'],'c0':-r['t']})
    G['f2'] = vec({'e2':1,'e1':-1,'cf':r['2'],'c1':-r['f']})
    G['t0'] = vec({'e0':1,'e1':-1,'ct':r['0'],'c1':-r['t']})
    G['t1'] = vec({'e1':1,'et':1,'ef':-1,'e2':-1,'ct':r['1'],'c2':-r['f']})
    G['t2'] = vec({'ct':r['2'],'c2':-r['t']})
    G['l0'] = vec({'e0':1,'et':-1,'cL':r['0']-r['t']})
    # l1: <1 -> <ff ; (ff)(0,L)= 2ef + cf*rf ; through-i of <ff: cL*(phi*rf + rf)
    G['l1'] = vec({'e1':1,'ef':-2,'cL':r['1']-(phi+1)*r['f'],'cf':-r['f']})
    G['l2'] = vec({'e2':1,'ef':-1,'et':-1,'cL':r['2']-(phi*r['t']+r['f']),'cf':-r['t']})
    A = np.array(cons + list(G.values()))
    best=None
    for nm in G:
        # Q part = G minus Lin: Q has only c-variables
        q = G[nm].copy(); q[6:] = 0
        # need some liveness: sum of c >= 1 normalization (homogeneous in c,e)
        Aub = np.vstack([-A, -np.ones((1,len(V)))*np.r_[np.ones(6),np.zeros(5)]])
        bub = np.r_[np.zeros(len(A)), -1.0]
        res = linprog(-q, A_ub=Aub, b_ub=bub, bounds=[(0,10)]*len(V), method='highs')
        if res.status==0 and -res.fun > 1e-9:
            if best is None or -res.fun > best[0]: best=(-res.fun,(nm,dict(zip(V,np.round(res.x,6)))))
    return best
