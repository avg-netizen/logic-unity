"""Certify comparisons after a ternary pad restricts a suffix gap to a regular range.

With binary prefix p of fixed length, pay an arbitrary offset per (p,pad)
and allow a polynomial of degree d in p for each fixed (pad,tail). Seek
weighted rewrite edges cancelling every term. Only integer checks certify.
"""
import argparse,json
from functools import lru_cache
from math import comb,gcd
from functools import reduce
from pathlib import Path
from itertools import product
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
from mixed_flow import path_between,shape_digits,NAMES,bits
from rewriting import T

def run(k,h,j,d,seconds,depth,method,exact,pads):
    P=2**k;H=3**h;S=2**(j+1)
    @lru_cache(maxsize=None)
    def label(n):
        q=1
        while q*2*P*H <= n:q*=2
        u,s=divmod(n,q);p,c=divmod(u,H)
        return p,c,q+s
    def val(p,c,s):
        q=1<<(s.bit_length()-1)
        return (p*H+c-1)*q+s
    def word(p,c,s):
        return '<'+bits(p)+shape_digits([3]*h,c)+bits(s)+'>'
    @lru_cache(maxsize=None)
    def feats(n):
        p,c,s=label(n)
        return {(0,p,c):1,**{(1+i,c,s):comb(p-P,i) for i in range(d+1) if p-P>=i}}
    assert val(*label(P*H))==P*H
    lo=P*H;hi=2**(j+1)*P*H
    ids={};rr=[];cc=[];vv=[];edges=[]
    for n in range(lo,hi):
        if pads is not None and label(n)[1] not in pads:continue
        t=n;hits=0
        while t>1 and hits<depth:
            t=T(t)
            if not lo<=t<hi or (pads is not None and label(t)[1] not in pads):continue
            p=path_between(word(*label(n)),word(*label(t)))
            if p is None:continue
            hits+=1
            a,b=feats(n),feats(t)
            ix=len(edges);edges.append((n,t,len(p),len({r for r,_ in p})==11))
            for key in a.keys()|b.keys():
                z=a.get(key,0)-b.get(key,0)
                if z:rr.append(ids.setdefault(key,len(ids)));cc.append(ix);vv.append(z)
    for i,e in enumerate(edges):
        if e[-1]:rr.append(len(ids));cc.append(i);vv.append(1)
    mat=coo_matrix((vv,(rr,cc)),shape=(len(ids)+1,len(edges))).tocsr()
    rhs=np.zeros(mat.shape[0]);rhs[-1]=1
    print('params',k,h,j,d,'edges',len(edges),'rows',len(ids),'nnz',mat.nnz,'all-rule',sum(e[-1] for e in edges),flush=True)
    res=linprog([e[2] for e in edges],A_eq=mat,b_eq=rhs,bounds=(0,None),method=method,options={'time_limit':seconds})
    print(res.message,flush=True)
    if not res.success:return
    support=np.flatnonzero(res.x>1e-8)
    print('support',len(support),flush=True)
    path=Path(__file__).parent/(f'pad_{k}_{h}_{j}_{d}_{depth}'+('' if pads is None else '_'+'-'.join(map(str,pads))))
    cert=[edges[i][:2] for i in support]
    Path(str(path)+'.json').write_text(json.dumps(cert)+'\n')
    if exact:
        from flint import fmpz_mat
        M=mat[:-1,support];M=M[np.unique(M.nonzero()[0])]
        print('exact matrix',M.shape,flush=True)
        U,dim=fmpz_mat(M.toarray().astype(int).tolist()).nullspace()
        assert dim==1,dim
        w=[int(U[i,0]) for i in range(len(support))]
        g=reduce(gcd,w);w=[x//(g if w[0]>0 else -g) for x in w]
        assert min(w)>0 and any(edges[i][-1] for i in support)
        bal={}
        for (a,b),z in zip(cert,w):
            assert val(*label(a))==a and val(*label(b))==b
            for n,sign in [(a,1),(b,-1)]:
                for key,v in feats(n).items():bal[key]=bal.get(key,0)+sign*z*v
        assert not any(bal.values())
        Path(str(path)+'_exact.json').write_text(json.dumps([[a,b,z] for (a,b),z in zip(cert,w)])+'\n')
        print('verified, maximum weight',max(w),flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('k',type=int);ap.add_argument('h',type=int);ap.add_argument('j',type=int);ap.add_argument('d',type=int)
    ap.add_argument('--seconds',type=int,default=50);ap.add_argument('--depth',type=int,default=1);ap.add_argument('--method',default='highs-ds');ap.add_argument('--exact',action='store_true')
    ap.add_argument('--pads',nargs='+',type=int)
    a=ap.parse_args();run(a.k,a.h,a.j,a.d,a.seconds,a.depth,a.method,a.exact,a.pads)
