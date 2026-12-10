"""Search a common signed linear functional on powers of one digit.

For each fixed context (p,s) its value at k is the marked value of p f^k s.
Different contexts spelling the same word at a given k have exactly equal value.
At each k, permit a nonnegative flow on Collatz comparisons of its words.
"""
import argparse
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from math import gcd,lcm
from pathlib import Path
import json
import numpy as np
from scipy.sparse import coo_matrix,vstack
from scipy.optimize import linprog
from mixed_flow import path_between,NAMES,bits

@lru_cache(maxsize=100000)
def binary_path(x,y):
    return path_between('<'+bits(x)+'>','<'+bits(y)+'>')

def step(n):
    return n//2 if n%2==0 else (3*n+1)//2

def contexts(nmin,nmax):
    return [(p, s) for d in range(nmin,nmax+1) for n in range(1<<d,2<<d)
            for j in range(d+1) if j==0 or (n>>(j-1)) & 1
            for p,s in [(n>>j,(n%(1<<j))+(1<<j))]]
    # One split per run of f: moving the split across f gives identical words at every k.

def inserted(p,s,k,digit):
    scale=1<<(s.bit_length()-1)
    return ((p<<k) + ((1<<k)-1)*digit -1)*scale + s

class Family:
    def __init__(self,ctx,ks,digit):
        self.ctx=ctx;self.ks=ks;self.digit=digit
        self.words=[];self.edges=[];self.strict=[]
        for k in ks:
            nums=[inserted(p,s,k,digit) for p,s in ctx]
            seen=set(nums); es=[];good=[]
            for x in sorted(seen):
                y=x;steps=0
                while y>1:
                    y=step(y);steps+=1
                    if y in seen:
                        es.append((x,y))
                        if k==ks[-1] and steps>=4:
                            path=binary_path(x,y)
                            if path and len({r for r,_ in path})==11:
                                good.append(len(es)-1)
                        break
            self.words.append(nums);self.edges.append(es);self.strict.append(good)

    def solve(self,signs,seconds,leading=False):
        rows=[];cols=[];coeffs=[]
        rowoff=0;coloff=len(self.ctx)
        for nums,es,sign in zip(self.words,self.edges,signs):
            ids={n:i for i,n in enumerate(sorted(set(nums)),rowoff)}
            for j,n in enumerate(nums):
                rows.append(ids[n]);cols.append(j);coeffs.append(1)
            for j,(a,b) in enumerate(es,coloff):
                rows.extend((ids[a],ids[b]));cols.extend((j,j));coeffs.extend((-sign,sign))
            rowoff+=len(ids);coloff+=len(es)
        if leading:
            blocks={p:i for i,p in enumerate(sorted({p for p,s in self.ctx}))}
            for j,(p,s) in enumerate(self.ctx):
                rows.append(rowoff+blocks[p]);cols.append(j);coeffs.append(1)
            rowoff+=len(blocks)
        for j in self.strict[-1]:
            rows.append(rowoff);cols.append(coloff-len(self.edges[-1])+j);coeffs.append(1)
        A=coo_matrix((coeffs,(rows,cols)),shape=(rowoff+1,coloff)).tocsr()
        rhs=np.zeros(rowoff+1);rhs[-1]=1
        obj=[0]*len(self.ctx)+[1]*(coloff-len(self.ctx))
        sol=linprog(obj,A_eq=A,b_eq=rhs,bounds=[(None,None)]*len(self.ctx)+[(0,None)]*(coloff-len(self.ctx)),options={'time_limit':seconds})
        if not sol.success: return sol.message
        vals=[Fraction(float(t)).limit_denominator(10**7) for t in sol.x]
        scale=lcm(*(v.denominator for v in vals))
        ws=[int(v*scale) for v in vals]
        zs=[[p,s,z] for (p,s),z in zip(self.ctx,ws) if z]
        off=len(self.ctx);steps=[]
        for k,sign,es in zip(self.ks,signs,self.edges):
            flow=[[a,b,w] for (a,b),w in zip(es,ws[off:]) if w]
            assert all(w>0 for _,_,w in flow)
            check=defaultdict(int)
            for p,s,z in zs: check[inserted(p,s,k,self.digit)]+=z
            for a,b,w in flow: check[a]-=sign*w;check[b]+=sign*w
            if any(check.values()): return 'nomination did not rationalize'
            steps.append(flow)
            off+=len(es)
        return {'signs':signs,'ctx':zs,'flow':steps}

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--nmin',type=int,default=0)
    ap.add_argument('--nmax',type=int,default=5)
    ap.add_argument('--ks',nargs='+',type=int,default=list(range(6)))
    ap.add_argument('--masks',nargs='+',type=int)
    ap.add_argument('--digit',type=int,default=0)
    ap.add_argument('--timeout',type=int,default=20)
    ap.add_argument('--output')
    ap.add_argument('--leading',action='store_true')
    args=ap.parse_args()
    ctx=contexts(args.nmin,args.nmax)
    fam=Family(ctx,args.ks,args.digit)
    print('contexts',len(ctx),'words',[len(set(ns)) for ns in fam.words],'strict candidates',len(fam.strict[-1]),flush=True)
    out={'digit':args.digit,'ks':args.ks,'certificates':{}}
    for mask in args.masks or range(1<<(len(args.ks)-1)):
        signs=[-1 if mask&(1<<i) else 1 for i in range(len(args.ks))]
        res=fam.solve(signs,args.timeout,args.leading)
        if isinstance(res,dict):
            print(mask,len(res['ctx']),list(map(len,res['flow'])),flush=True)
            out['certificates'][str(mask)]=res
        else: print(mask,res,flush=True)
    if args.output: (Path(__file__).parent/args.output).write_text(json.dumps(out)+'\n')
if __name__=='__main__': main()
