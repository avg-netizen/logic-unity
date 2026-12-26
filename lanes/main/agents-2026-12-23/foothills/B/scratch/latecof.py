"""Cofinality and completeness for late.py.  python3 latecof.py N m L K X: words up to length L below X (a word, commas);
all normal terms with <= K signs below value(X): are they values?  For the missing ones: the smallest listed word above, and whether
its calls pass the term."""
import sys
from late import *
from bisect import bisect_right
from functools import cmp_to_key
N,m,L,K=[int(x) for x in sys.argv[1:5]]; X=tuple(int(x) for x in sys.argv[5].split(","))
W=[w for w in sorted(words(N,m,L)) if w<X]+[X]; f=[value(w,m) for w in W]
wrong=[(a,b) for a,b,x,y in zip(W,W[1:],f,f[1:]) if cmp(x,y)>=0]
S=set(f); top=f[-1]; ck=cmp_to_key(cmp); F=[ck(x) for x in f]
T=[t for k in range(1,K+1) for t in terms(k) if all(s[0]==0 for s in t) and cmp(t,top)<0]; mi=[t for t in T if t not in S]
print("words",len(W),"wrong",len(wrong),wrong[:2],"terms",len(T),"missing",len(mi),"top",show(top))
never=0
for t in sorted(mi,key=ck):
    # walk down: the word whose value is t, or the word whose calls stay below t
    w=X; ok=None
    for _ in range(400):
        if w[-1]==0: y=w[:-1]; 
        else:
            n=1; y=None
            while n<12:
                z=step(w,n,m)
                if cmp(value(z,m),t)>=0: y=z; break
                n+=1
            if y is None: ok=("STUCK",w); break
        if cmp(value(y,m),t)==0: ok=("hit",y); break
        if cmp(value(y,m),t)<0: ok=("STUCK",w); break
        w=y
    if ok is None or ok[0]=="STUCK":
        never+=1
        if never<=12: print("  ",show(t),ok, show(value(ok[1],m)) if ok else "")
print("not reached",never)
