# Ordered trees, the head farthest to the right is cut; n+1 copies TWO levels up where there is room:
# head at height >= 3: the subtree of the grandparent (after the cut) is copied; height 2: the parent, as usual
import os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from hydra_right import KIND,elements,sample
def h(t): return 0 if t==() else 1+h(t[-1])     # height of the head farthest to the right
def calls(t,n):
    if t==(): return []
    v=t[-1]; k=h(t)
    if k==1: return [t[:-1]]
    if k==2: return [t[:-1]+(v[:-1],)*(n+1)]
    if k==3: return [t[:-1]+(v[:-1]+(v[-1][:-1],),)*(n+1)]
    return [t[:-1]+(s,) for s in calls(v,n)]
