"""python3 loops/ranks.py NAME [LENGTH [MAX]]: guessed ranks for small elements"""
import sys,os,itertools,runpy
H=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[H,H+'/..']
import proveorder as P, types
from collection import L; from loopdsl import loop
n=next(x for x in L if sys.argv[1] in x); v,b,_=L[n]; M=types.SimpleNamespace(); M.VARS,M.step,M.elements,_=loop(v,b); S=P.System(M)
T=P.Table(S,int(sys.argv[2]) if len(sys.argv)>2 else 4); mx=int(sys.argv[3]) if len(sys.argv)>3 else 7; kinds=[x.split(':') for x in v.split()]; val={}
for x,r in T.rank.items():
    e=[sum((a>>(S.n-1-i)&1)<<j for j,a in enumerate(x)) for i in range(S.n)]; o=[]; i=0
    for a,k in kinds:
        if k=='N': o.append(e[i]); i+=1
        else: o.append(e[i]-e[i+1]); i+=2
    val[tuple(o)]=P.showrank(r) if r is not None else '?'
print(n,v,b); rng=[sorted({t[i] for t in val if abs(t[i])<=mx}) for i in range(len(kinds))]; w=max(len(val[t]) for t in val if all(abs(c)<=mx for c in t))+1
for h in itertools.product(*rng[:-2]):
    if h: print('first:',h)
    if len(rng)==1: print(' '.join(f'{c}:{val[(c,)]}' for c in rng[0] if (c,) in val)); break
    print(f'{kinds[-2][0]}\\{kinds[-1][0]}'.rjust(5),*[str(c).rjust(w) for c in rng[-1]])
    for a in rng[-2]: print(str(a).rjust(5),*[val.get(h+(a,c),'').rjust(w) for c in rng[-1]])
