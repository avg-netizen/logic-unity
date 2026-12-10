"""Test categorical ternary moment balance with several binary terminal suffixes."""
from pathlib import Path
import argparse,itertools,json
from functools import lru_cache
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
from mixed_flow import path_between,shape_digits,bits,NAMES
from rewriting import T

def run(k,j,d,limit,method,side,offset):
    H=3**k
    @lru_cache(None)
    def split(n):
        q=1
        while 2*q*H<=n:q*=2
        if side=='right':
            c,s=divmod(n,q)
            return shape_digits([3]*k,c-H),bits(q+s)
        p,c=divmod(n,H)
        return shape_digits([3]*k,c),bits(p)
    def word(n):
        c,s=split(n);return '<'+(c+s if side=='right' else s+c)+'>'
    @lru_cache(None)
    def feat(n):
        c,s=split(n);xs=[int(v)*3**i for i,v in enumerate(c) if v!='0']
        return {(s,sum(ss)) for i in range(d+1) for ss in itertools.combinations(xs,i)} | ({('offset',c)} if offset else set())
    hi=(2**(j+1))*H; ids={};rr=[];cc=[];vv=[];edges=[]
    for n in range(H,hi):
        if n%3==0:continue
        m=n
        while m>1:
            m=T(m)
            if not H<=m<hi:continue
            p=path_between(word(n),word(m))
            if p is None:continue
            a,b=feat(n),feat(m)
            i=len(edges);edges.append((n,m,len(p),len({r for r,_ in p})==11))
            for zs,v in [(a-b,1),(b-a,-1)]:
                for z in zs:rr.append(ids.setdefault(z,len(ids)));cc.append(i);vv.append(v)
            break
    for i,e in enumerate(edges):
        if e[-1]:rr.append(len(ids));cc.append(i);vv.append(1)
    mat=coo_matrix((vv,(rr,cc)),shape=(len(ids)+1,len(edges))).tocsr()
    rhs=np.zeros(mat.shape[0]);rhs[-1]=1
    print('params',k,j,d,side,'edges',len(edges),'moments',len(ids),'nz',mat.nnz,'strong',sum(e[-1] for e in edges),flush=True)
    res=linprog(np.zeros(len(edges)),A_eq=mat,b_eq=rhs,bounds=(0,None),method=method,options={'time_limit':limit})
    print(res.message,flush=True)
    if res.success:
        zz=np.flatnonzero(res.x>1e-12);print('support',len(zz),flush=True)
        (Path(__file__).parent/f'trit_tail_{k}_{j}_{d}_{side}_{offset}.json').write_text(json.dumps([edges[i][:2] for i in zz])+'\n')
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('k',type=int);ap.add_argument('j',type=int);ap.add_argument('d',type=int);ap.add_argument('side',choices=['right','left']);ap.add_argument('--seconds',type=int,default=50);ap.add_argument('--method',default='highs-ipm')
    ap.add_argument('--offset',action='store_true')
    a=ap.parse_args();run(a.k,a.j,a.d,a.seconds,a.method,a.side,a.offset)
