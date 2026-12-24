"""noclos.py MAPFILE N B n: finite sets of n names below B, NO closure (the level dia of the note), but with all partial maps as diagram (dC of steps.py).
Is there a diagram with two minimal copies? Diagrams with a copy that is closed in the sense of Clo are skipped, not looked at."""
import sys, itertools as I, io, contextlib
Bn,n=int(sys.argv[3]),int(sys.argv[4])
with contextlib.redirect_stdout(io.StringIO()): import steps
from steps import dC
from facts import holds, ends
def clo(X): return len(X)>=4 and holds(X[:3],1) and holds(X[:4],1) and all(ends(X[:i+2],i) for i in range(3,len(X)-1))
D={}
for X in I.combinations(range(Bn),n): D.setdefault(dC(X),[]).append(X)
sk=0; out=[]
for d,v in D.items():
    if any(clo(X) for X in v): sk+=1; continue
    m=[X for X in v if not any(Y!=X and all(a<=b for a,b in zip(Y,X)) for Y in v)]
    if len(m)>1: out.append((m[0][-1],m,sorted((c,sorted(s)) for c,s in d)))
out.sort(key=lambda t:max(x[-1] for x in t[1]))
print('n',n,'below',Bn,'diagrams',len(D),'skipped',sk,'with two or more minimal copies',len(out)); [print(m,d) for _,m,d in out[:3]]
