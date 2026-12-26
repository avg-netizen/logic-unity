# Worms: the last letter 0 falls away; otherwise h t a -> h (t a-1)^(n+1), t the longest end with letters >= a
import itertools
KIND='word'; LETTERS=4
def elements(n): return itertools.product(range(min(LETTERS,n+1)),repeat=n)
def calls(x,n):
    if not x: return []
    a=x[-1]; y=x[:-1]
    if a==0: return [y]
    i=len(y)
    while i and y[i-1]>=a: i-=1
    return [y[:i]+(y[i:]+(a-1,))*(n+1)]
def sample(r): return tuple(r.randrange(4) for _ in range(r.randint(6,9)))
