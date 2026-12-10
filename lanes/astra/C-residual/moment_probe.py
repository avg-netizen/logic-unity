"""Find candidate positive sums of same-length orbit comparisons annihilating bit monomials."""
from itertools import combinations
import sys

import numpy as np
from scipy.optimize import linprog

from prefix_geometry import bits, derive, finite_tree


def run(k, deg):
    low = 1 << k
    parent, _, _ = finite_tree(2*low-1)
    masks = [sum(1<<i for i in ids) for t in range(1,deg+1) for ids in combinations(range(k),t)]
    edges = []
    cols = []
    for a in range(low,2*low):
        b = parent[a]
        while b and b < low:
            b=parent[b]
        if b:
            edges.append((a,b))
            cols.append([int(a & m == m)-int(b & m == m) for m in masks]+[1])
    # A feasible solution only nominates a certificate. Counts and word paths need exact replay.
    res = linprog(np.zeros(len(edges)), A_eq=np.array(cols).T, b_eq=[0]*len(masks)+[1],
                  bounds=(0,None),method='highs')
    print("length", k, "degree",deg,"edges",len(edges),"solver status",res.status,flush=True)
    if res.success:
        print("support size",sum(res.x>1e-8))
        return [(a,b,v) for (a,b),v in zip(edges,res.x) if v>1e-8]


if __name__=='__main__':
    for k in map(int,sys.argv[2:]):
        result=run(k,int(sys.argv[1]))
        if result:
            print(result[:6])
            break
