# For every word k: names xs with image k[xs] below n; compare "some word has row xs (step l)" with the same for k[xs].
import numpy as np, itertools, sys
n=int(sys.argv[1]); N=2**n
T=np.load('/tmp/claude-1002/s/862958720427/scratchpad/T%d.npy'%n)
def v2(x): return (x & -x).bit_length()-1
crit=[None]+[v2(a) for a in range(1,N+1)]
act=[None]+[tuple([v2(int(T[a,2**i])) for i in range(n)]+[n]) for a in range(1,N+1)]
pairs={(crit[a],act[a]) for a in range(1,N+1)}
print("different actions",len(pairs))
def real(xs,l):
    return any(c==xs[0] and all(f[xs[i]]==xs[i+l] for i in range(len(xs)-l)) for c,f in pairs)
from functools import lru_cache
real=lru_cache(None)(real)
for L in (3,4,5):
  for l in range(1,L-1):
    up=0; bad={}; tot=0
    for c,f in pairs:
        for xs in itertools.combinations(range(n),L):
            ys=tuple(f[i] for i in xs)
            if ys[-1]>=n: continue
            tot+=1
            a,b=real(xs,l),real(ys,l)
            if a and not b: up+=1
            if b and not a: bad.setdefault((xs,ys),(c,f))
    print("length",L,"step",l,"tests",tot,"lost upward",up,"gained upward",len(bad))
    for (xs,ys),(c,f) in sorted(bad.items())[:4]:
        w=min(a for a in range(1,N+1) if (crit[a],act[a])==(c,f)); 
        v=[a for a in range(1,N+1) if crit[a]==ys[0] and all(act[a][ys[i]]==ys[i+l] for i in range(L-l))][0]
        print("  ",xs,"->",ys,"by word",w,"; row of image realized by word",v)
