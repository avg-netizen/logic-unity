"""Seek a common integer suffix imbalance for each signed set of prefix rows."""
from pathlib import Path
import sys
from fractions import Fraction
from math import lcm
from collections import defaultdict
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'C-residual'))
from prefix_geometry import positions, bits, derive, NAMES, finite_tree


def forest(prefix, limit, parents):
    selected = {positions(prefix, s):s for s in range(1,limit+1)}
    edges = []
    for x,s in selected.items():
        y = parents[x]
        while y and y not in selected:
            y = parents[y]
        if y:
            edges.append((s,selected[y]))
    return edges


def solve(prefixes, forests, mask, limit):
    n = len(prefixes)
    row, col, val = [], [], []
    count = 0
    for j,edges in enumerate(forests):
        sign = 1 if mask & (1<<j) else -1
        for a,b in edges:
            for h in range(1,n) if j==0 else [j]:
                d = sign if j==0 else -sign
                row.extend([(h-1)*limit+a-1,(h-1)*limit+b-1])
                col.extend([count,count])
                val.extend([d,-d])
            count += 1
    row.extend([(n-1)*limit]*len(forests[0]))
    col.extend(range(len(forests[0])))
    val.extend([1]*len(forests[0]))
    mat = coo_matrix((val,(row,col)),shape=((n-1)*limit+1,count)).tocsr()
    rhs = np.zeros(mat.shape[0]); rhs[-1] = 1
    sol = linprog(np.ones(count),A_eq=mat,b_eq=rhs,bounds=(0,None),method='highs',options={'time_limit':40})
    if not sol.success:
        return None
    vals=[Fraction(float(x)).limit_denominator(10**7) for x in sol.x]
    scale=lcm(*(x.denominator for x in vals))
    flows=[]
    balance=None
    k=0
    for i,edges in enumerate(forests):
        sign=1 if mask & (1<<i) else -1
        subset=[]
        gap=defaultdict(int)
        for a,b in edges:
            w=int(vals[k]*scale); k+=1
            if w:
                assert w>0
                subset.append((a,b,w))
                gap[a]+=w*sign
                gap[b]-=w*sign
        gap={a:b for a,b in gap.items() if b}
        assert gap and (balance is None or balance==gap)
        balance=gap
        flows.append(subset)
    return flows


def run(prefixes, limit):
    parents,*_=finite_tree(positions(max(prefixes),limit))
    forests=[forest(p,limit,parents) for p in prefixes]
    print(prefixes,limit,'edges',list(map(len,forests)),flush=True)
    for mask in range(1,2**(len(prefixes)-1)):
        sol=solve(prefixes,forests,mask,limit)
        print(mask, 'no support' if sol is None else [len(v) for v in sol],flush=True)
        if sol:
            for p,edges in zip(prefixes,sol):
                rules=set()
                for a,b,w in edges:
                    path=derive('<'+bits(positions(p,a))+'>','<'+bits(positions(p,b))+'>')
                    rules.update(s for s,_ in path)
                if len(rules)!=11: print('  missing at',p,set(NAMES)-rules,flush=True)

if __name__=='__main__':
    run(list(map(int,sys.argv[2:])),int(sys.argv[1]))
