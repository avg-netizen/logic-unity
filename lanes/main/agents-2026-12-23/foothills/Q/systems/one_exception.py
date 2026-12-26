# Letters 0, 1: h 1^k 1 -> h (1^k 0)^(n+1), but before 0^e (10)^k 1 with (e,k) on a list one letter more is copied
import itertools
KIND='word'; LIST={(1,2),(2,3),(3,1)}
def elements(n): return itertools.product((0,1),repeat=n)
def calls(x,n):
    if not x: return []
    y=x[:-1]
    if x[-1]==0: return [y]
    i=len(y)
    while i and y[i-1]: i-=1
    e=next((j for j,a in enumerate(x) if a),0); k=(len(y)-e)//2
    if (e,k) in LIST and y==(0,)*e+(1,0)*k: i-=2
    return [y[:i]+(y[i:]+(0,))*(n+1)]
def sample(r): return tuple(r.randrange(2) for _ in range(r.randint(8,11)))
