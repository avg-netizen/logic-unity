"""Ternary moments in words with one fixed binary letter in several positions."""
from functools import lru_cache
from itertools import combinations
import json, sys, argparse
from pathlib import Path
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
from mixed_flow import shape_digits,path_between,NAMES
from rewriting import T

def probe(k,d,pos,seconds,method):
    base=2*3**k
    @lru_cache(maxsize=None)
    def word(n,j):
        return '<'+shape_digits([3]*j+[2]+[3]*(k-j),n-base)+'>'
    @lru_cache(maxsize=None)
    def feat(n,j):
        w=word(n,j)[1:-1]
        bit=w[j];digits=w[:j]+w[j+1:]
        trits=[int(c)*3**i for i,c in enumerate(digits) if c!='0']
        return {(j,bit,sum(A)) for r in range(d+1) for A in combinations(trits,r)}
    ids={}; rr=[];cc=[]; vv=[];edges=[]
    def edge(n,j,m,i,p):
        eid=len(edges);e=(n,j,m,i,len(p),len({s for s,_ in p})==11);edges.append(e)
        a,b=feat(n,j),feat(m,i)
        for sign,terms in [(1,a-b),(-1,b-a)]:
            for h in terms: rr.append(ids.setdefault(h,len(ids)));cc.append(eid);vv.append(sign)
    for n in range(base,2*base):
        for j,i in zip(pos,pos[1:]):
            p=path_between(word(n,j),word(n,i));assert p is not None
            edge(n,j,n,i,p)
        v=n
        while v>1:
            v=T(v)
            if base<=v<2*base:
                # Each start can hit a range of alternative spellings. Keep its earliest one.
                for j in pos:
                    for i in pos:
                        p=path_between(word(n,j),word(v,i))
                        if p is not None:
                            edge(n,j,v,i,p);break
                break
    for j,e in enumerate(edges):
        if e[-1]:rr.append(len(ids));cc.append(j);vv.append(1)
    mat=coo_matrix((vv,(rr,cc)),shape=(len(ids)+1,len(edges))).tocsr()
    rhs=np.zeros(mat.shape[0]);rhs[-1]=1
    print(k,d,pos,'edges',len(edges),'constraints',len(ids),'all-rule',sum(e[-1] for e in edges),flush=True)
    res=linprog([e[-2] for e in edges],A_eq=mat,b_eq=rhs,bounds=(0,None),method=method,options={'time_limit':seconds})
    print(res.message,flush=True)
    if res.success:
        keep=np.flatnonzero(res.x>1e-8)
        path=Path(__file__).parent/f'mixedmom_{k}_{d}_{len(pos)}'
        print('support',len(keep),flush=True)
        Path(str(path)+'.json').write_text(json.dumps([edges[i] for i in keep])+'\n')
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('k',type=int);ap.add_argument('d',type=int);ap.add_argument('pos',nargs='+',type=int);ap.add_argument('--seconds',type=int,default=80);ap.add_argument('--method',default='highs-ipm')
    a=ap.parse_args();probe(a.k,a.d,a.pos,a.seconds,a.method)
