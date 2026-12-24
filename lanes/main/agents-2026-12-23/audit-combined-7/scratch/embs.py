# embsX read from the formula (E on lists of trees), against Definition 1.5 of arXiv 2511.11196v2 by brute force
from itertools import combinations, product
from functools import lru_cache
lab=[0,1,2]; LE={(0,0),(1,1),(2,2),(0,1),(1,0),(0,2),(1,2)}   # 0 ~ 1 < 2, a quasi-order that is not antisymmetric
trees={1:[(q,()) for q in lab]}
def lists(n,m):
    if m==0: return [()] if n==0 else []
    return [(t,)+r for k in range(1,n-m+2) for t in trees.get(k,[]) for r in lists(n-k,m-1)]
for n in range(2,5): trees[n]=[(q,l) for q in lab for m in (1,2,3) for l in lists(n-1,m)]
@lru_cache(None)
def E(x,y):                      # third clause of embsX: x = p[k],x'   y = q[l],y'
    if not x: return True
    if not y: return False
    (p,k),x1=x[0],x[1:]; (q,l),y1=y[0],y[1:]
    return E(x,y1) or ((E(((p,k),),l) or ((p,q) in LE and (k!=() or l==()) and E(k,l))) and E(x1,y1))
@lru_cache(None)
def D(s,t):                      # Definition 1.5
    (p,ss),(q,ts)=s,t
    if not ss and not ts and (p,q) in LE: return True
    if any(D(s,u) for u in ts): return True
    return bool(ss) and (p,q) in LE and any(all(D(a,ts[j]) for a,j in zip(ss,c)) for c in combinations(range(len(ts)),len(ss)))
T=[t for n in trees for t in trees[n]]
bad=sum(E((s,),(t,))!=D(s,t) for s in T for t in T)
print(len(T),'trees,',len(T)**2,'pairs,',sum(D(s,t) for s in T for t in T),'embedded,',bad,'differences')
