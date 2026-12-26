"""Outpost 18, search for a counterexample.  Random words, also ones not reached from (0,N); values of ladder2 for m = 0, 1.
1. Does the value fall with every call (then it is an upper bound of the rank)?  2. value for m = 0 <= value for m = 1?
3. m = 1: contents X of a point of kind q replaced by T p(X), kind p >= kind q: does the value stay or grow?"""
import random,sys
from ladder2 import value,cmp,step,forest
from ladder import jump
random.seed(int(sys.argv[1])); R=int(sys.argv[2])
def word(L,K):
    w=[0]
    while len(w)<L:
        a=random.randint(0,w[-1]+K+1); w.append(a)
        if jump(w,len(w)-1)>K+1: w.pop()
    return tuple(w)
def unf(F,b=-1):
    o=[]
    for j,S in F: o.append(b+j); o+=unf(S,b+j)
    return o
def tup(F): return tuple((j,tup(S)) for j,S in F)
def ins(F,q,T,p):
    """wrap the contents of one random point"""
    pts=[]
    def go(F,path):
        for i,(j,S) in enumerate(F): pts.append((path+(i,),j)); go(S,path+(i,))
    go(F,()); path,j=random.choice(pts)
    p=j+random.randint(0,2)
    T=tuple((max(k,p),S) for k,S in T)   # in a word the jumps of siblings do not rise
    T=tuple(sorted(T,key=lambda t:-t[0]))
    def ch(F,path):
        i=path[0]; k,S=F[i]
        S2=T+((p,S),) if len(path)==1 else ch(S,path[1:])
        return F[:i]+((k,S2),)+F[i+1:]
    return ch(F,path)
bad={}
def note(k,x):
    bad.setdefault(k,[]).append(x)
n=0
for _ in range(R):
    w=word(random.randint(2,7),random.choice((1,2,3))); n+=1
    for m in (0,1):
        v=value(w,m)
        for c in (1,2,3):
            y=step(w,c,m)
            if y and cmp(value(y,m),v)>=0: note("call does not fall, m=%d"%m,(w,y)); break
    if cmp(value(w,0),value(w,1))>0: note("m=0 above m=1",(w,))
    F=tup(forest(w)); T=tup(forest(word(random.randint(1,2),2)))[:random.randint(0,1)]
    x=tuple(unf(ins(F,0,T,0)))
    for m in (0,1):
        if cmp(value(w,m),value(x,m))>0: note("wrapping lowers, m=%d"%m,(w,x))
print("words",n)
for k,l in sorted(bad.items()): print(k,len(l),min(l,key=lambda t:(sum(map(len,t)),t)))
