"""the step automata of trees/*.py against the rules written directly for multisets; and the orders against the formulas"""
import sys,os
from collections import Counter
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..')); import provetree as P, importlib.util
def load(n):
    f=os.path.join(os.path.dirname(os.path.abspath(__file__)),'../trees',n); sp=importlib.util.spec_from_file_location('m',f); M=importlib.util.module_from_spec(sp); sp.loader.exec_module(M); return M,P.System(M)
def run(M,t): return 0 if t is None else M.T[t[0]][run(M,t[1])][run(M,t[2])]
def ms1(t):
    c=Counter(); k=0
    while t: c[k]+=P.size(t[2]); k+=1; t=t[1]
    return +c
def ms2(t):
    c=Counter(); i=0
    while t:
        for j,m in ms1(t[2]).items(): c[i,j]+=m
        i+=1; t=t[1]
    return +c
def hydra(x,y): return any(x[k] and +(x-Counter([k]))==+(y-Counter({k-1:y[k-1]-x[k-1]})) and (k==0 and x-Counter([k])==y or k>0 and y[k-1]>x[k-1]) for k in x)
def multi(x,y): return any(all(y[j]==x[j]-(j==k) for j in set(x)|set(y) if j>=k) for k in x)
def pairs(x,y):
    for (i,j) in x:
        z=x-Counter([(i,j)]); d=y-z
        if z-y: continue
        if (i,j)==(0,0) and not d or j>0 and set(d)=={(i,j-1)} or i>0 and sum(d.values())==1 and next(iter(d))[0]==i-1: return True
    return False
def length(t,both=False): return 0 if t is None else 1+length(t[1])
def grown(x,y,two):                                       # the spine of the hydra files never changes its length
    return length(x)==length(y)
for name,ms,rule,m in(('hydra2.py',ms1,hydra,7),('multiset.py',ms1,multi,7),('multiset_pairs.py',ms2,pairs,7)):
    M,S=load(name); xs=P.trees(S.V,m); V=[ms(x) for x in xs]; wrong=n=yes=0
    for x,u in zip(xs,V):
        for y,v in zip(xs,V):
            if length(x)!=length(y): continue
            n+=1; r=rule(u,v); yes+=r; a=S.R.acc[run(S.R,P.pair(x,y))]
            if a and not r or r and not a and name!='multiset_pairs.py': wrong+=1
            elif r and not a:                              # allowed only where an inner spine of y is shorter than that of x
                s,t=x,y; short=False
                while s: short|=length(t[2])<length(s[2]); s,t=s[1],t[1]
                wrong+=not short
    print(name,len(xs),'elements,',n,'pairs of equal length,',yes,'steps, wrong:',wrong)
    if hasattr(M,'order'):
        H=P.minimize(P.explore(lambda x,l,r:M.order(*x,l,r),lambda q:M.right(q),2,S.L)[0]); key=lambda c:sorted(c.elements(),reverse=True)
        print('   order against the formula, wrong:',sum(H.acc[run(H,P.pair(x,y))]!=(key(u)<=key(v)) for x,u in zip(xs,V) for y,v in zip(xs,V)))
