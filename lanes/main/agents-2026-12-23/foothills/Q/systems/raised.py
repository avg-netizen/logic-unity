# Words over the naturals, first letter 0, copies raised. Last letter a > 0, p = the last letter < a, d = a-1-p:
# h p t a -> h (p t) (p t)+d (p t)+2d ...
import itertools
KIND='word'; TOP=3
def inside(x): return x==() or x[0]==0
def elements(n): return [(0,)+y for y in itertools.product(range(TOP+1),repeat=n-1)]
def calls(x,n):
    if not x: return []
    a=x[-1]
    if a==0: return [x[:-1]]
    c=max(i for i in range(len(x)-1) if x[i]<a); d=a-1-x[c]
    return [x[:c]+tuple(u+i*d for i in range(n+1) for u in x[c:-1])]
def sample(r): return (0,)+tuple(r.randrange(4) for _ in range(r.randint(5,6)))
