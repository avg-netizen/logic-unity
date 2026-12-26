# multiset order on numbers (Dershowitz, Manna): one k is replaced by any finite number of smaller numbers. c_k = how often k occurs, written as in hydra2.py.
import os,sys; sys.path.insert(0,os.path.dirname(__file__))
from hydra2 import NIL,valid,ok
def step(a,b,l,r):
    n=None                                                 # chains: '=', '-' (one less), '*' (other)
    x=l if l==NIL else l[0]
    if r==NIL:
        x='=' if x==NIL else x
        if (a,b)==(1,1): n=x
        elif (a,b)==(1,0): n='-' if l==NIL else '*'
        else: n='*'
    s=None
    if (a,b)==(1,1):
        y='same' if l==NIL else l[1]; z='=' if r==NIL else r[0]
        s='done' if y=='done' and z else {('same','='):'same',('same','-'):'done'}.get((y,z))
    return (n,s) if n or s else None
def good(q): return q!=NIL and q[1]=='done'
