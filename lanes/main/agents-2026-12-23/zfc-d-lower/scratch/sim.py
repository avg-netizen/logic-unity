"""sim.py: how far does the run of a tape follow the iBLP order? weak embedding = increasing map of rows (0->0,1->1) that keeps
the first point and all pairs (point, point `step` places before it) of every row; no ladders, no marks."""
import sys; import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from cov import op,S,four,P,D,shX
from iblp import piv,rd
import run
import blp as B
def prs(r): a=r[1]; l=r[0]; return [(a[i+l],a[i]) for i in range(len(a)-l)]
def emb(X,Y):
    """is X weakly embedded into Y? returns the least map"""
    n=len(X); PY=[set(prs(r)) for r in Y]
    def rec(v,f):
        if v>n: return f
        r=X[v-1]
        for w in range(f[-1]+1 if v>1 else 1, len(Y)-(n-v)+1):
            g=f+[w]
            if v==1 and w!=1: break
            y=Y[w-1]
            if g[r[1][0]]==y[1][0] and all((g[a],g[b]) in PY[w-1] for a,b in prs(r)):
                z=rec(v+1,g)
                if z: return z
        return None
    return rec(1,[0])
def tape(name,p,k):
    out=[p]
    while len(out)<k:
        c=B.case(p)
        if c in('zero',): break
        p=B.delete(p) if c in('del','successor') else B.E(p,EI) if c=='limit' else B.M(p); out.append(p)
        if len(p[0])>60: break
    return out
for nm,X,t in (('S(2,3,4,5)',four,run.T(((2,3,4,5),1))),('P',P,run.P),('D',D,run.D)):
  for EI in (1,2):
    R=tape(nm,t,400); Rd=[rd(q) for q in R]; print(nm,'E index',EI,'tapes',len(R),'max rows',max(len(q) for q in Rd))
    tg={'[1]':op(X,1),'[2]':op(X,2),'[3]':op(X,3),'[4]':op(X,4),'[2][1]':op(op(X,2),1),'[2][2]':op(op(X,2),2),'[3][1]':op(op(X,3),1),'[3][2]':op(op(X,3),2),'[1][2]':op(op(X,1),2),'[1][3]':op(op(X,1),3)}
    print('   ',{k:next((i for i,q in enumerate(Rd) if emb(Y,q)),None) for k,Y in tg.items()})
