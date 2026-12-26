"""The rule without a loop. v(j,X) for X = S k(Z), k >= j: with m = v(j,Z), comb as in anylabels.py: let l be the least label of X with l >= j, q = l+1.
If q < k: u = v(q,X), result max(u, comb(V,m,q(u))); otherwise comb(V,m,k(v(k,Z))). Compared with anylabels.py; and facts used in the proof."""
import sys
sys.argv=['x','6','7']
import anylabels as A, labels as L
from functools import lru_cache
@lru_cache(None)
def f(j,X):
    if not X: return ()
    k,Z=X[-1]; V=f(j,X[:-1]); e=(k,f(k,Z))
    if k<j: return A.add(V,e)
    m=f(j,Z); q=min(l for l in A.occ(X) if l>=j)+1
    if q<k:
        u=f(q,X); return max(u,A.comb(V,m,(q,u)))
    return A.comb(V,m,e)
def g(j,X,q):  # the same with a chosen level q
    k,Z=X[-1]; u=f(q,X); return max(u,A.comb(f(j,X[:-1]),f(j,Z),(q,u)))
if __name__=='__main__':
    c={k:0 for k in 'same anyq H Hm'.split()}; n=0; ex={}
    def bad(k,x): c[k]+=1; ex.setdefault(k,x)
    for lb,S in (((0,1,2,3),6),((0,2,100,101),5),((0,1,3,100),5),((1,2,4),6)):
      for s in range(1,S):
        for X in A.allr(s,lb):
          k,Z=X[-1]
          for j in (0,1,2,3,4,100,101):
            n+=1; a=f(j,X)
            if a!=A.v(j,X): bad('same',(j,X))
            for q in (1,2,3,4,100,101):
                if j<q<k:
                    if not any(j<=l<q-1 for l in A.occ(X)) or q==j+1:
                        if q in (1,2,3,4,101) and g(j,X,q)!=a: bad('anyq',(j,q,X,a,g(j,X,q)))
                    if q==j+1 or q in(1,2,3,4):
                        if not all(x>=(q,f(q,X)) or x[0]<q for x in a): bad('H',(j,q,X,a))
                    if q==j+1 and not all(x>=(q,f(q,X)) for x in a): bad('Hm',(j,q,X,a))
    print(n,c); [print(k,x) for k,x in ex.items()]
