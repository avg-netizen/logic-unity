"""Outpost 17, lower bound: a system in which only the kinds in I go down without a bound (others over at most m points) imitates the
unbounded system with len(I) kinds.  Kind k there = any kind in [i_k, i_(k+1)) here.  Checks single calls on random words."""
import random
from ladder import par, jump
def call(w,n,free,m):
    if w[-1]==0: return w[:-1]
    i=len(w)-1; j=jump(w,i); c=par(w,i); k=0
    if j>1:
        while (free(j-1) or k<m) and par(w,c) is not None and jump(w,c)>=j: c=par(w,c); k+=1
    t=w[c:-1]; d=w[-1]-1-w[c]
    return w[:c]+sum((tuple(x+q*d for x in t) for q in range(n)),())
def shape(w): return tuple(par(w,i) for i in range(len(w)))
def ks(w): return tuple(jump(w,i)-1 for i in range(len(w)))
def build(pa,k):
    w=[]
    for p,x in zip(pa,k): w.append((w[p] if p is not None else -1)+x+1)
    return tuple(w)
def fits(w,b,I): return shape(w)==shape(b) and all(sum(i<=x for i in I)==y for x,y in zip(ks(w),ks(b)))
if __name__=="__main__":
    random.seed(1); N=0
    while N<200000:
        K=random.choice((1,2,3)); I=sorted(random.sample(range(1,8),K)); m=random.choice((0,1,2)); L=random.randint(2,8)
        b=(0,)
        for _ in range(L-1):
            a=random.randint(0,b[-1]+K+1); c=b+(a,)
            if jump(c,len(c)-1)>K+1: continue
            b=c
        if b[-1]==0: continue
        lo=[0]+I; hi=I+[10]
        w=build(shape(b),[0 if q is None else random.randint(lo[y],hi[y]-1) for q,y in zip(shape(b),ks(b))])
        if shape(w)!=shape(b): continue
        n=random.randint(1,3); b2=call(b,n,lambda j:True,0); free=lambda j:j in I
        y=ks(b)[-1]; goal=lo[y]
        while ks(w)[-1]>goal: w=call(w,2,free,m)[:len(w)]      # one step down; the letters after it are taken away one by one
        w2=call(w,n,free,m)
        assert fits(w2,b2,I),(w,b,I,m,w2,b2); N+=1
    print("calls imitated",N)
