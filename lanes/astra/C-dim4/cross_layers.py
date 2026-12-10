"""Search for ordered values of a linear functional on the affine powers of f."""
import argparse
from collections import defaultdict
from fractions import Fraction
from functools import reduce
from math import lcm
from pathlib import Path
import json
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
from insertion_probe import contexts,inserted,step,binary_path,NAMES

class CrossLayers:
    def __init__(self,contexts,ks,digit):
        self.contexts=contexts;self.ks=ks;self.digit=digit
        self.words=[[inserted(p,s,k,digit) for p,s in contexts] for k in ks]
        universe=set.union(*(set(w) for w in self.words))
        parent={}
        for u in universe:
            v=u
            while v>1:
                v=step(v)
                if v in universe:break
            if u!=1:parent[u]=v
        self.parent=parent
        self.strong={a for a,b in parent.items() if len({n for n,_ in binary_path(a,b)})==11}
        self.index={}
        self.table={}
        for i in range(len(ks)):
            for j in range(i):
                paths=[]
                for u,v in zip(self.words[i],self.words[j]):
                    p=[];q=[]
                    while u>1:
                        p.append(u);u=parent[u]
                    while v>1:
                        q.append(v);v=parent[v]
                    while p and q and p[-1]==q[-1]:p.pop();q.pop()
                    paths.append((p,q))
                self.table[i,j]=paths
    def solve(self,mask,seconds):
        signs=[-1 if mask>>i&1 else 1 for i in range(len(self.ks))]
        rows=[];cols=[];values=[];strict=defaultdict(int);off=0
        for (i,j),pp in self.table.items():
            if signs[i]==signs[j]:continue
            index={}
            for c,(p,q) in enumerate(pp):
                for path,sgn in [(p,signs[i]),(q,-signs[i])]:
                    for a in path:
                        idx=index.setdefault(a,len(index))
                        rows.append(off+idx);cols.append(c);values.append(-sgn)
                        if i==len(signs)-1 and j==i-1 and a in self.strong:strict[c]+=sgn
            off+=len(index)
        for c,value in strict.items():
            if value:rows.append(off);cols.append(c);values.append(-value)
        A=coo_matrix((values,(rows,cols)),shape=(off+1,len(self.contexts))).tocsr()
        rhs=np.zeros(off+1);rhs[-1]=-1
        sol=linprog(np.zeros(len(self.contexts)),A_ub=A,b_ub=rhs,bounds=(None,None),method='highs',options={'time_limit':seconds})
        if not sol.success:return sol.message
        fr=[Fraction(float(v)).limit_denominator(10**7) for v in sol.x]
        scale=lcm(*(f.denominator for f in fr));ws=[int(f*scale) for f in fr]
        cert=[[p,s,w] for (p,s),w in zip(self.contexts,ws) if w]
        costs=[]
        for (i,j),pp in self.table.items():
            if signs[i]==signs[j]:continue
            f=defaultdict(int)
            for w,(p,q) in zip(ws,pp):
                if not w:continue
                for a in p:f[a]+=signs[i]*w
                for a in q:f[a]-=signs[i]*w
            if min(f.values())<0:return 'exact reconstruction failed'
            if i==len(signs)-1 and j==i-1:assert any(f.get(a,0) for a in self.strong)
            costs.append(sum(w>0 for w in f.values()))
        return {'contexts':cert,'flow_counts':costs}

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--nmax',type=int,default=5)
    ap.add_argument('--ks',nargs='+',type=int,default=list(range(6)))
    ap.add_argument('--digit',type=int,default=0)
    ap.add_argument('--timeout',type=int,default=20)
    ap.add_argument('--masks',nargs='+',type=int)
    ap.add_argument('--output')
    a=ap.parse_args()
    fam=CrossLayers(contexts(0,a.nmax),a.ks,a.digit)
    print('contexts',len(fam.contexts),'nodes',len(fam.parent),flush=True)
    results={}
    for m in a.masks or range(1<<(len(a.ks)-2),1<<(len(a.ks)-1)):
        res=fam.solve(m,a.timeout)
        if isinstance(res,dict):
            results[m]=res
            print(m,len(res['contexts']),res['flow_counts'],flush=True)
        else:print(m,res,flush=True)
    if a.output:(Path(__file__).parent/a.output).write_text(json.dumps(results)+'\n')
