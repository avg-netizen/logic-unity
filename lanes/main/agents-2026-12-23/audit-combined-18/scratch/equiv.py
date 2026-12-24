"""equiv.py: Lemma 1 gives the value of the library only up to equivalence: a word for which the two sums are different as lists and equivalent."""
import sys,os,random
H=os.path.dirname(os.path.abspath(__file__));sys.path.insert(0,os.path.join(H,'../../rows-recognized/scratch'))
from star import *
import skel;ecmp=skel.ecmp
one=('m','s','s',(),());big=('r',one);A=[('s'),one,big,('m','s','s',(big,),(0,)),('m','s',big,(),()),('m',big,'s',(),()),('m','s','s',(one,),(0,)),('m','s',one,(),())]
P=[(x,y) for x in A for y in A if comp(x,0)!=comp(y,0) and ecmp(comp(x,0),comp(y,0))==0]
print('pairs of equivalent, different kids',P[:3],len(P))
r=random.Random(2);n=d=0;first=None
for x,y in P:
    for _ in range(4000):
        m=r.randint(2,7);w=tuple(r.randrange(2+k) for k in range(m));E=[comp(x,0),comp(y,0)]
        u=comp(('m','s','s',(x,y),w),0)[3];v=value(2,E,w);n+=1
        assert skel.T['scmp'](v,u)==0
        if u!=v:
            d+=1
            if first is None or m<len(first[0]): first=(w,(x,y),u,v)
print('words',n,'sums different as lists',d,'smallest',first)
