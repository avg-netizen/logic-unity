# As raised.py, but the last letter may pass over one point whose jump is at least its own (jump 1 passes over none)
import os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import raised as R
KIND='word'; inside=R.inside; elements=R.elements; sample=R.sample
def par(x,i): return next((j for j in range(i-1,-1,-1) if x[j]<x[i]),None)
def calls(x,n):
    if not x: return []
    a=x[-1]
    if a==0: return [x[:-1]]
    p=par(x,len(x)-1); j=a-x[p]; c=p
    if j>1:
        q=par(x,p)
        if q is not None and x[p]-x[q]>=j: c=q
    d=a-1-x[c]
    return [x[:c]+tuple(u+i*d for i in range(n+1) for u in x[c:-1])]
