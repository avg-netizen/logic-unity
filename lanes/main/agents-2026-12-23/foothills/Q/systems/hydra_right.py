# Ordered trees; the head farthest to the right is cut, n+1 copies one level up
KIND='tree'; M={0:[()]}
def elements(k):   # k = number of points above the root
    if k not in M: M[k]=[a+(v,) for i in range(1,k+1) for a in elements(k-i) for v in elements(i-1)]
    return M[k]
def calls(t,n):
    if not t: return []
    v=t[-1]
    if v==(): return [t[:-1]]
    if v[-1]==(): return [t[:-1]+(v[:-1],)*(n+1)]
    return [t[:-1]+(s,) for s in calls(v,n)]
def rnd(r,k): return () if k==0 else (lambda i: rnd(r,k-i)+(rnd(r,i-1),))(r.randint(1,k))
def sample(r): return rnd(r,r.randint(7,11))
