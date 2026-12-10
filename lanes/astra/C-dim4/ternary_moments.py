"""Nominate and exactly verify moment-balanced derivations on equal-length ternary words."""
from functools import lru_cache,reduce
from itertools import combinations
from math import gcd
from pathlib import Path
import argparse,json
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
from mixed_flow import shape_digits,path_between,NAMES
from rewriting import T

def run(k,d,limit,output,exact=False,method="highs",units=False,aggregate=False):
    base=3**k; rows={};rowids=[];colids=[];entries=[];routes=[]
    @lru_cache(maxsize=None)
    def features(n):
        digits=shape_digits([3]*k,n-base)
        if units: digits=digits[:-1]+("0" if digits[-1]=="2" else digits[-1])
        uses=[(i,int(t)*3**i) for i,t in enumerate(digits) if t!='0']
        return {sum(y for _,y in A) for r in range(1,d+1) for A in combinations(uses,r)}
    def word(x):return '<'+shape_digits([3]*k,x-base)+'>'
    for a in range(base,base*2):
        if units and a%3==0:continue
        b=a
        while b>1:
            b=T(b)
            if base<=b<2*base:
                p=path_between(word(a),word(b))
                assert p is not None,(a,b)
                h=len(routes);routes.append((a,b,len(p),len({r for r,_ in p})==11,{r for r,_ in p}))
                u,v=features(a),features(b)
                for sign,masks in [(1,u-v),(-1,v-u)]:
                    for m in masks:
                        rowids.append(rows.setdefault(m,len(rows)));colids.append(h);entries.append(sign)
                break
    for j,e in enumerate(routes):
        if (not aggregate and e[3]) or aggregate:rowids.append(len(rows));colids.append(j);entries.append(1)
    mat=coo_matrix((entries,(rowids,colids)),shape=(len(rows)+1,len(routes))).tocsr()
    rhs=np.zeros(mat.shape[0]);rhs[-1]=1
    print('k degree candidates moments all-rule',k,d,len(routes),len(rows),sum(z[3] for z in routes),flush=True)
    inequalities={}
    if aggregate:
        # All weights sum to 1. Every rule must occur on a positively weighted path.
        # The margin below is a search parameter. Exact integer verification uses only positivity.
        neg=np.array([[-int(rule in e[4]) for e in routes] for rule in NAMES])
        inequalities={'A_ub':neg,'b_ub':np.full(len(NAMES),-1e-7)}
    sol=linprog([e[2] for e in routes],A_eq=mat,b_eq=rhs,bounds=(0,None),method=method,**inequalities,options={'time_limit':limit})
    print(sol.message,flush=True)
    if not sol.success:return
    ids=np.flatnonzero(sol.x>1e-9)
    pair=[routes[i][:2] for i in ids]
    print('support',len(pair),'steps',sum(routes[i][2] for i in ids),flush=True)
    dest=Path(__file__).parent
    (dest/output).write_text(json.dumps({'k':k,'D':d,'support':pair})+'\n')
    if exact:
        from flint import fmpz_mat
        Z=fmpz_mat(mat[:-1,ids].toarray().astype(int).tolist())
        M,dim=Z.nullspace()
        assert dim==1,dim
        ws=[int(M[i,0]) for i in range(M.nrows())];g=reduce(gcd,ws)
        ws=[w//(g if ws[0]>0 else -g) for w in ws]
        assert min(ws)>0
        bal={}
        for (a,b),w in zip(pair,ws):
            for n,sign in [(a,1),(b,-1)]:
                for key in features(n):bal[key]=bal.get(key,0)+sign*w
        assert not any(bal.values())
        (dest/('exact_'+output)).write_text(json.dumps({'k':k,'D':d,'edges':[[a,b,w] for (a,b),w in zip(pair,ws)]})+'\n')
        print('exact max digits',len(str(max(ws))),flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('k',type=int);ap.add_argument('d',type=int)
    ap.add_argument('--seconds',type=int,default=90);ap.add_argument('--exact',action='store_true')
    ap.add_argument('--method',default='highs');ap.add_argument('--units',action='store_true');ap.add_argument('--aggregate',action='store_true')
    a=ap.parse_args();run(a.k,a.d,a.seconds,f'ternary_{a.k}_{a.d}_{a.method}.json',a.exact,a.method,a.units,a.aggregate)
