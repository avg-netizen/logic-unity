"""facts.py MAPFILE N: the finite facts of mixed-closed, from the maps printed by tab.c (another recursion and another program than lav.py, clo.py).
A row (xs, l) holds: some map has critical name xs[0] and sends xs[i] to xs[i+l] for all i < len - l. Entries < N only."""
import sys, itertools as I
N=int(sys.argv[2]); maps={}
for line in open(sys.argv[1]):
    t=tuple(map(int,line.split())); maps.setdefault(t[0],[]).append(t[1:])
cache={}
def holds(xs,l):
    k=(xs,l)
    if k not in cache:
        cache[k]=xs[0]<N and any(all(f[xs[i]]==xs[i+l] for i in range(len(xs)-l)) for f in maps.get(xs[0],()))
    return cache[k]
def allowed(n):  # Qi, Definition 2.6
    return [l for l in range(1,n+1) if (n%2==1 and 2*l+1==n) or (n==4 and l==1) or (n>4 and n%2==0 and 2*l in (n,n-2))]
def diagram(X):
    return frozenset((s,l) for n in range(3,len(X)+1) for s in I.combinations(range(len(X)),n) for l in allowed(n) if holds(tuple(X[i] for i in s),l))
print('N',N)
print('rows ending in 2,3:',[(s+(2,3),l,holds(s+(2,3),l)) for k in (1,2) for s in I.combinations(range(2),k) for l in allowed(k+2)])
x,y=(0,2,3,5,6,7),(1,2,3,4,6,7)
if N>=8:
    d=diagram(x); print('same diagram',d==diagram(y),sorted(d))
    low=[z for z in I.combinations(range(8),6) if all(a<=min(b,c) for a,b,c in zip(z,x,y))]
    print('increasing tuples below both',len(low),'with this diagram',[z for z in low if diagram(z)==d])
    print('all copies with entries < 8',[z for z in I.combinations(range(8),6) if diagram(z)==d])
def ends(X,i):  # rows with the last places i, i+1
    return [(s+(i,i+1),l) for k in range(1,i+1) for s in I.combinations(range(i),k) for l in allowed(k+2) if holds(tuple(X[j] for j in s+(i,i+1)),l)]
q=[X for X in I.combinations(range(N),4) if holds(X[:3],1) and holds(X,1)]
print('closed sets with 4 points, entries < N:',len(q),q if N<15 else '')
five=[X+(d,) for X in q for d in range(X[3]+1,N) if ends(X+(d,),3)]
print('closed sets with 5 points:',five,{X:ends(X,3) for X in five})
print('names in some closed set with 4 or 5 points, entries < N:',sorted({p for X in q+five for p in X}))
