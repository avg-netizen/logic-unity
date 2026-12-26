# NOTE 3.2, r = 2: B = blocks Z, W, Z, W, ... one after the other; A = B with one more block that has Z and W on the same levels.
import itertools
from ladder import comp,words
def pts(blocks,levels,size):
    return [(n,a,c,y) for n,b in enumerate(blocks) for a in range(levels) for c,k in enumerate(b) for y in comp(k,size)]
def link(blocks,x,z,lmax):
    return words(x[1:],z[1:],blocks[x[0]],1,lmax) if x[0]==z[0] else frozenset()
def pats(blocks,levels,size,n):
    P=pts(blocks,levels,size); E={}
    for x,z in itertools.combinations(P,2): E[x,z]=link(blocks,x,z,2)
    return {tuple(E[p] for p in itertools.combinations(s,2)) for s in itertools.combinations(P,n)}
Z,W=['Z'],['W']
for n in (2,3):
    B=pats([Z,W]*3,2,3,n); A=pats([Z,W]*2+[['Z','W']]+[Z,W],2,3,n)
    print('points',n,'B',len(B),'A',len(A),'only A',len(A-B),'only B',len(B-A))
f,g,fg,o=frozenset(['f']),frozenset(['g']),frozenset(['f','g']),frozenset()
Q=(o,fg,o,o,f,o)      # x1<x2<f x1<f x2, f x1 = g x1, f x2 != g x2
def has(blocks,levels,size):
    P=pts(blocks,levels,size)
    return any(link(blocks,a,c,1)==fg and link(blocks,b,d,1)==f for a,b,c,d in itertools.combinations(P,4))
print('Q in B',has([Z,W]*2,3,3),' Q in the mixed block',has([['Z','W']],3,3))
