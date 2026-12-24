# Definition 1.5 of arXiv 2511.11196v2 as printed, against the test of KT(Sigma), and the padding map. Own code.
from functools import lru_cache
from itertools import product,combinations
import random
random.seed(3)
@lru_cache(None)
def pe(t,s):  # t embeds in s; tree = (label,(children)); labels compared by equality
    p,T=t;q,S=s
    if not T and not S and p==q: return True
    if any(pe(t,x) for x in S): return True
    if T and S and p==q:
        return any(all(pe(T[k],S[i[k]]) for k in range(len(T))) for i in combinations(range(len(S)),len(T)))
    return False
@lru_cache(None)
def ck(s,t):
    p,S=s;q,T=t
    if not T: return s==t
    return any(ck(s,x) for x in T) or (bool(S) and p==q and all(map(ck,S,T)))
def rt(n):
    if n==0: return ('a%d'%random.randrange(2),())
    k=[random.randrange(n) for _ in range(3)]
    return ('b%d'%random.randrange(2),tuple(rt(i) for i in k))
n=pos=0
for _ in range(200000):
    s,t=rt(random.randrange(3)),rt(random.randrange(6))
    assert pe(s,t)==ck(s,t); n+=1; pos+=pe(s,t)
print('coincide on closed terms:',n,'pairs,',pos,'embedded')
@lru_cache(None)
def trees(n): # unlabelled ordered trees with n nodes, branching <=3
    if n==1: return [('*',())]
    r=[]
    for k in (1,2,3):
        for c in product(range(1,n),repeat=k):
            if sum(c)==n-1: r+=[('*',x) for x in product(*map(trees,c))]
    return r
A1=('a1',())
def enc(t):
    c=tuple(enc(x) for x in t[1])
    return ('b%d'%(len(c)-1),c+(A1,)*(3-len(c))) if c else ('a0',())
L=[t for n in range(1,8) for t in trees(n)]
bad=sum(ck(enc(s),enc(t)) and not pe(s,t) for s in L for t in L)
print('padding:',len(L),'trees,',len(L)**2,'pairs, failures',bad)
