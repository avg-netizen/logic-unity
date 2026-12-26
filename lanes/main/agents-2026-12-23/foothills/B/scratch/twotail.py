# Finite bounds 2 in place of "none", with a bound 1 behind them: words of the list with 2, values of the list with u.  python3 twotail.py B/scratch R/scratch u,1 2 L S
import sys
sys.dont_write_bytecode=True; sys.setrecursionlimit(20000)
sys.path[:0]=[sys.argv[1],sys.argv[2]]
from bounds2 import V, cmp, add, opow, kinds, forest, wpow, terms, show, bounds
b=[x if x=='u' else int(x) for x in sys.argv[3].split(',')]; two=int(sys.argv[4]); L=int(sys.argv[5]); Sg=int(sys.argv[6]); N=len(b)+2
m=dict(enumerate(b+[0],1)); E=V(m,N)
def f(w):
    t=()
    for _,X in kinds(forest(w)): t=add(t,(opow(0,E.val(X)),))
    return t
for r in (99,two):
    W=sorted(bounds.words(N,L,{i:r if x=='u' else x for i,x in m.items()})); vals=[f(w) for w in W]
    bad=sum(cmp(x,y)>=0 for x,y in zip(vals,vals[1:])); top=((0,wpow(E.base(N-1))),); H=set(vals)
    T=[t for k in range(1,Sg+1) for t in terms(k) if all(x[0]==0 for x in t) and cmp(t,top)<0]
    mi=[t for t in T if t not in H]
    print(b,"u =",r,"words",len(W),"wrong",bad,"above",sum(cmp(v,top)>=0 for v in vals),"terms",len(T),"missing",len(mi),[show(t) for t in mi[:3]],flush=True)
