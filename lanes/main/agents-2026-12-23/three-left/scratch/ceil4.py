# ceil4.py: the wide rows over D_k (+ pair) that reach D_{k+1}: do they only run into D_{k+1} itself (same rank), or pass a longer tape ?
from rules import *
from fam import D
from over import rc
from ceil import wide
from ceil3 import ok
def meets(X,T,lim=40,size=4000):
    """follow the calls of X (no cuts); at T exactly after m calls by rule 5: rank equal. Returns (m, 'equal') or the first tape that begins with T, or None"""
    for m in range(lim):
        if X==T: return m,'equal'
        if X[:len(T)]==T: return m,'longer',len(X),show(X[len(T):])[:80]
        if rule(X) not in (2,5) or len(X)>size: return m,'stop rule',rule(X)
        X=call(X)
    return None
for k in (1,2,3):
    a=2*k+2; T=D(k); G=T+[((a,a+1,a+2,a+3),1)]
    for Z,w in ((T,2*k+6),(G,2*k+7)):
        if k==3 and Z is G: continue
        n=len(Z)+1
        for r in wide(n,w):
            X=Z+[r]
            if ok(X) and isinstance(rc(X,D(k+1),1500),int) and X!=D(k+1): print('D_%d%s'%(k,'' if Z is T else '+pair'),r,'->',meets(X,D(k+1)),flush=True)
