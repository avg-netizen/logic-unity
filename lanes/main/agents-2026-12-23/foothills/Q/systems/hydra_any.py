# Ordered trees; any head may be cut, n+1 copies one level up
import os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from hydra_right import KIND,elements,rnd
def inner(c,n):   # cuts above the root of c, not at it
    for j,d in enumerate(c):
        for i in range(len(d)):
            if d[i]==(): yield c[:j]+(d[:i]+d[i+1:],)*(n+1)+c[j+1:]
        for s in inner(d,n): yield c[:j]+(s,)+c[j+1:]
def calls(t,n): return [t[:i]+t[i+1:] for i in range(len(t)) if t[i]==()]+list(inner(t,n))
def sample(r): return rnd(r,r.randint(6,8))
