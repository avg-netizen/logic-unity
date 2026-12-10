"""Necessary planar determinant-sign constraints if a binary trailing f has rank three.
The SAT assignments from this probe need not be realizable over the reals."""
import argparse
from itertools import combinations, product
from pathlib import Path
from pysat.solvers import Cadical195

def problem(n,path,grassmann):
    solver=Cadical195(); ids={};nextid=0
    def new():
        nonlocal nextid
        nextid+=1;return nextid
    def variable(key):
        if key not in ids:
            p,m=new(),new();ids[key]=[p,m];solver.add_clause([-p,-m])
        return ids[key]
    def signs(triple):
        inversions=sum(triple[i]>triple[j] for i,j in combinations(range(3),2))
        a=variable(tuple(sorted(triple)))
        return a[::-1] if inversions%2 else a
    cuts=[]
    for line in Path(path).read_text().splitlines():
        p,m,*_=map(int,line.split())
        cuts.append((p,m))
    def masks(indices):
        t=(1<<len(indices))-1
        out={t}
        for p,m in cuts:
            P=M=0
            for k,i in enumerate(indices):
                P|=((p>>i)&1)<<k;M|=((m>>i)&1)<<k
            if P|M==t:out.update((P,M))
        return out
    triples=[]
    for tri in combinations(range(n),3):
        if {1,2,4}<=masks(tri):
            triples.append(tri);solver.add_clause(signs(tri))
    print('forced independent triples',len(triples),flush=True)
    def cancellation(terms):
        pos=[v[0] for v in terms];neg=[v[1] for v in terms]
        for a in pos:solver.add_clause([-a]+neg)
        for a in neg:solver.add_clause([-a]+pos)
    for quad in combinations(range(n),4):
        obs=masks(quad)
        dets=[signs(quad[:i]+quad[i+1:]) for i in range(4)]
        for mask in obs:
            if mask>7:continue
            cancellation([d[::-1] if bool(mask & (1<<i))==bool(i%2) else d for i,d in enumerate(dets)])
        # The always-positive column supplies the all-positive cut, independently of paths.
        cancellation([d[::-1] if i%2 else d for i,d in enumerate(dets)])
    def link_prod(a,b,c):
        # c has the sign of a*b, including zeros.
        for i,j in product(range(2),repeat=2):solver.add_clause([-a[i],-b[j],c[i^j]])
        for z in c:
            solver.add_clause([-z]+a);solver.add_clause([-z]+b)
    for k in range(1,6):
        for j in range(1<<(k-1)):
            levels={i:(1<<k)*(i+1)+j-1 for i in range(n) if (1<<k)*(i+1)+j<=n}
            if len(levels)<3:continue
            d=variable(('map',k,j))
            for tri in combinations(levels,3):
                link_prod(d,signs(tri),signs(tuple(levels[i] for i in tri)))
    if grassmann:
        for five in combinations(range(n),5):
            for a in five:
                b,c,d,e=[i for i in five if i!=a]
                terms=[]
                for n1,n2,rev in [((a,b,c),(a,d,e),0),((a,b,d),(a,c,e),1),((a,b,e),(a,c,d),0)]:
                    v=[new(),new()]
                    solver.add_clause([-v[0],-v[1]])
                    link_prod(signs(n1),signs(n2),v)
                    terms.append(v[::-1] if rev else v)
                cancellation(terms)
    solver.add_clause([signs(triples[0])[0]]) if triples else None
    print('variables',nextid,'clauses',solver.nof_clauses(),flush=True)
    print('satisfiable',solver.solve(),flush=True)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('n',type=int);ap.add_argument('file');ap.add_argument('--grassmann',action='store_true')
    args=ap.parse_args();problem(args.n,args.file,args.grassmann)
