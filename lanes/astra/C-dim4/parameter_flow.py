"""A single cross-context Collatz flow for a fixed proposed dependence of powers."""
import argparse
from collections import defaultdict
from functools import reduce
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.sparse import coo_matrix, csr_matrix, hstack, vstack
from scipy.optimize import linprog
from insertion_probe import contexts,inserted,step,binary_path,NAMES

class Model:
    def __init__(self,nmax,ks,digit,leading=False):
        self.contexts=contexts(0,nmax)
        self.ks=ks;self.digit=digit
        words=[[inserted(p,s,k,digit) for p,s in self.contexts] for k in ks]
        universe=sorted(set.union(*(set(x) for x in words)));self.universe=universe
        idx={n:i for i,n in enumerate(universe)};self.parent=[]
        self.strong=[]
        for i,a in enumerate(universe):
            if a==1: continue
            b=a
            while b>1:
                b=step(b)
                if b in idx:break
            if b not in idx:continue
            self.parent.append((i,idx[b]))
            path=binary_path(a,b)
            if len({r for r,_ in path})==11:self.strong.append(len(self.parent)-1)
        self.mats=[]
        for ns in words:
            self.mats.append(coo_matrix((np.ones(len(ns)),([idx[x] for x in ns],list(range(len(ns))))),shape=(len(universe),len(ns))).tocsr())
        row=[];col=[];v=[]
        for j,(a,b) in enumerate(self.parent):
            row.extend([a,b]);col.extend([j,j]);v.extend([-1,1])
        self.flow=coo_matrix((v,(row,col)),shape=(len(universe),len(self.parent))).tocsr()
        self.norm=coo_matrix((np.ones(len(self.strong)),(np.zeros(len(self.strong),dtype=int),self.strong)),shape=(1,len(self.parent))).tocsr()
        self.groups=csr_matrix((0,len(self.contexts)))
        if leading:
            ps={p:i for i,p in enumerate(sorted({c[0] for c in self.contexts}))}
            self.groups=coo_matrix((np.ones(len(self.contexts)),([ps[p] for p,_ in self.contexts],np.arange(len(self.contexts)))),shape=(len(ps),len(self.contexts))).tocsr()
        print('contexts',len(self.contexts),'words',len(universe),'edges',len(self.parent),'strong',len(self.strong),flush=True)
    def solve(self,u,seconds=15):
        M=sum(a*m for a,m in zip(u,self.mats))
        A=vstack([hstack([M,self.flow]),hstack((self.groups,csr_matrix((self.groups.shape[0],len(self.parent))))),
                  hstack([csr_matrix((1,len(self.contexts))),self.norm])]).tocsr()
        rhs=np.zeros(A.shape[0]);rhs[-1]=1
        cost=[0]*len(self.contexts)+[1]*len(self.parent)
        ans=linprog(cost,A_eq=A,b_eq=rhs,bounds=[(None,None)]*len(self.contexts)+[(0,None)]*len(self.parent),options={'time_limit':seconds})
        if not ans.success:return ans.message
        k=len(self.contexts); nz=np.flatnonzero(abs(ans.x[:k])>1e-9)
        return [(self.contexts[i],Fraction(float(ans.x[i])).limit_denominator(10**6)) for i in nz]

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('n',type=int);ap.add_argument('--ks',nargs='+',type=int,default=[1,2,3,4]);ap.add_argument('--u',action='append');ap.add_argument('--leading',action='store_true')
    a=ap.parse_args();fam=Model(a.n,a.ks,0,a.leading)
    for us in a.u or ['-1,3,-3,1','1,1,-1,1','-1,-1,-1,1','1,-1,-1,1','0,0,-1,1','10,20,-10,1','-10,-20,-10,1']:
        u=list(map(int,us.split(',')));ans=fam.solve(u)
        print(u,ans[:4] if isinstance(ans,list) else ans,'support',len(ans) if isinstance(ans,list) else '-',flush=True)
