# As raised.py with jumps 1 and 2 only (letters are at most 2 above their parent)
import os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import raised as R
KIND='word'; inside=R.inside; calls=R.calls
def ok(x):
    return all(a==0 or a-max((x[j] for j in range(i) if x[j]<a and all(x[k]>=a for k in range(j+1,i))),default=0)<=2 for i,a in enumerate(x))
def elements(n): return [x for x in R.elements(n) if ok(x)]
def sample(r):
    while 1:
        x=R.sample(r)
        if ok(x): return x
