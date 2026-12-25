"""Shift facts for sums. An ordinal < w^w is a nonincreasing tuple of exponents."""
import random
random.seed(2)
def add(x,y):
    return y if not x else (x if not y else tuple(e for e in x if e>=y[0])+y)
def rnd(lo,hi,n): return tuple(sorted((random.randint(lo,hi) for _ in range(random.randint(0,n))),reverse=True))
def rel(y,z):
    """(s,v) with y = d+s canonical, s = last term of y, z = d+v, v >= s; None if there is no such v (then not y <|1 z)."""
    if not y or z<=y: return None
    d,s=y[:-1],y[-1:]
    i=0
    while i<len(d) and i<len(z) and z[i]==d[i]: i+=1
    v=z[i:]                                  # left subtraction -d+z; v may absorb terms of d
    assert add(d,v)==z
    return (s,v) if v>=s else None
cnt=0; hit=0; iv=0
for _ in range(400000):
    a=random.randint(1,3)
    d=tuple(e for e in rnd(a,6,3)); z=tuple(e for e in rnd(a,6,3))      # all terms >= w^a
    u,w=rnd(0,6,4),rnd(0,6,4)
    if u<(a,) or w<(a,) or u==w: continue
    if u>w: u,w=w,u
    # (1) between d+u and d+w the pair (s,v) is the one of u, w itself
    assert rel(add(d,u),add(d,w))==rel(u,w),(d,u,w)
    cnt+=1; hit+=rel(u,w) is not None
    # (2) copies: indecomposables >= w^a go, in order, to larger-than-X ones below w^a (exponents scaled); smaller ones are fixed
    K=100; big=sorted({e for e in u+w if e>=a}); f={e:(a*K-50+i) for i,e in enumerate(big)}
    g=lambda x: tuple(f[e] if e>=a else e*K for e in x)          # target exponents in units of 1/K
    Z=tuple(e*K for e in z)
    cu,cw=g(u),g(w)
    r0=rel(u,w); r1=rel(add(Z,cu),add(Z,cw))
    assert add(Z,cu)==Z+cu and (r1==(None if r0 is None else (g(r0[0]),g(r0[1])))),(z,u,w)
    assert (add(Z,cu)[-1]<add(Z,cw)[-1])==(add(d,u)[-1]<add(d,w)[-1])
    # (3) interval: if y <|1 q can hold and y < x < q then the pair for x has the same s and a smaller v
    x=add(d,rnd(0,6,4)); y=add(d,u); q=add(d,w); R=rel(y,q)
    if R and y<x<q:
        S=rel(y,x); assert S and S[0]==R[0] and S[1]<R[1]; iv+=1
print(cnt,'pairs,',hit,'with a candidate relation,',iv,'interval cases: ok')
