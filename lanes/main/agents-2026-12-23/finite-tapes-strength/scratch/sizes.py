"""Sizes along W0/t0/t1/...: nodes N(W) of the names, symbols qs(V(W)) of their values, sizes of the label sets and of the codes of labels.
Checked in each step, n = N(W), m = |t|, e = size of the largest code of a label of t: N(W/t) <= (4n)^m * 2^(8 e^2);  qs(V(W)) <= 40 N(W);  s(X/b) <= s(X) * 2^(8 |b|^2);  |f(x)| <= 4|x|.
Control: the bound 3n, without the part from the recursion on t, for the names. Uses nt-order/scratch (sys_g.py, upper_g.py), unchanged."""
import sys, random, math
sys.dont_write_bytecode=True
sys.path.insert(0,'/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/nt-order/scratch')
from upper_g import *
import sys_g as Y
def qs(u,memo):
    if u==S: return 2
    k=id(u)
    if k not in memo: n,p,q,s=u; memo[k]=(n+1+qs(p,memo)+qs(q,memo)+1+sum(qs(a,memo)+2 for a,_ in s),u)
    return memo[k][0]
def lz(xs): m={}; return 1+sum(qs(a,m)+2 for a in xs)
def sg(X):
    if isinstance(X,(Y.Sum,Y.Prod)): return 1+sum(map(sg,X.X))
    if isinstance(X,Y.Words): return 1+sg(X.X)
    if isinstance(X,Y.T): return 1+sg(X.A)+sg(X.C)
    return 1
def el(x): return 1+sum(map(el,x)) if isinstance(x,tuple) else 1
def N(w,memo):
    k=id(w)
    if k not in memo: memo[k]=(1+sum(1+sum(N(p,memo) for p in pl if p!='*')+(sg(L.X) if L else 0) for _,pl,L in w.b),w)
    return memo[k][0]
def codes(w,t):
    """sizes of the codes of labels that occur when W/t is formed"""
    out=[]
    if t[0]=='c': return out
    for b in w.b:
        if not w.inb(b,t): continue
        sy,pl,L=b
        for i,p in enumerate(pl): out+=codes(w if p=='*' else p,t[i+1])
        if sy=='k': out.append(el(L.code(tl(t[2]))[0]))
    return out
def names(rounds,seed,steps,cap):
    st=b1=b2=ctl=0; top={}; r1=0
    for r in range(rounds):
        rng=random.Random(seed+r); P=[]
        for d in (1,2,3): P=list(dict.fromkeys(P+[t for t in (rt(rng,d,P) for _ in range(80)) if size(t)<14]))
        X=start(); cur=[t for t in P if t[0]!='c']; n=N(X,{})
        for k in range(steps):
            if not cur: break
            t=rng.choice(cur); e=max(codes(X,t),default=0); Z=X.quot(t); n2=N(Z,{}); m=size(t); st+=1
            if math.log2(n2)>m*math.log2(4*n)+8*e*e: b1+=1
            if n2>3*n: ctl+=1
            q=qs(Z.val(),{}); r1=max(r1,q/n2)
            if q>40*n2: b2+=1
            top[k]=max(top.get(k,0),n2)
            cur=[s for s in cur if not emb(t,s)]; X,n=Z,n2
            if n>cap: break
    return dict(steps=st,name_bound_wrong=b1,value_bound_wrong=b2,largest_qs_over_N=round(r1,2),control_wrong=ctl,largest_N={k:v for k,v in top.items()})
def labs(rounds,seed,steps):
    st=b=v=mp=0; r1=r2=r3=0
    for r in range(rounds):
        rng=random.Random(seed+r); P=list({rlab(rng,rng.choice([2,3])) for _ in range(80)}); X=Y.LAB; cur=[x for x in P if x!='c']
        for _ in range(steps):
            if not cur: break
            t=rng.choice(cur); Q,f=X.quot(t); s,s2=sg(X),sg(Q); st+=1
            r1=max(r1,math.log2(s2/s)/el(t)**2)
            if math.log2(s2/s)>8*el(t)**2: b+=1
            z=lz(Q.val()); r3=max(r3,z/s2)
            if z>20*s2: v+=1
            nx=[]
            for x in cur:
                if X.leq(t,x): continue
                y=f(x); r2=max(r2,el(y)/el(x)); mp+=el(y)>4*el(x); nx.append(y)
            X,cur=Q,nx
            if s2>200000: break
    return dict(steps=st,set_bound_wrong=b,value_bound_wrong=v,code_bound_wrong=mp,largest_log_ratio=round(r1,3),largest_code_ratio=round(r2,2),largest_lz_over_s=round(r3,2))
if __name__=='__main__':
    print('labels',labs(200,1,4),flush=True); print('names',names(150,1,4,20000),flush=True)
