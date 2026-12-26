# The worms in another writing: letter a is written 1^a 0. Words of 0 and 1 that end in 0. Same steps as worms.py.
import os,sys,itertools; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import worms as W
KIND='word'
def dec(x):
    r=[];k=0
    for a in x:
        if a: k+=1
        else: r.append(k); k=0
    return tuple(r)
def enc(y): return tuple(c for a in y for c in (1,)*a+(0,))
def inside(x): return x==() or x[-1]==0
def elements(n): return [y+(0,) for y in itertools.product((0,1),repeat=n-1)]
def calls(x,n): return [enc(y) for y in W.calls(dec(x),n)]
def sample(r): return enc(tuple(r.randrange(4) for _ in range(r.randint(3,6))))
