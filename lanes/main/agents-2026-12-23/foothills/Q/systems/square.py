# A control: names, but the maps need arithmetic. Words 1^k 2^m 0^r. 0 falls away; 2 -> 0^n;
# the k-th letter 1 becomes 2^n if k is a square, 0^n if not. So 1^k has the rank w^2.j + w.r with j, r read off from k.
import math
KIND='word'
def inside(x): return list(x)==sorted(x,key=lambda a:(1,2,0).index(a))
def elements(n): return [(1,)*k+(2,)*m+(0,)*(n-k-m) for k in range(n+1) for m in range(n-k+1)]
def sq(k): return math.isqrt(k)**2==k
def calls(x,n):
    if not x: return []
    if x[-1]==0: return [x[:-1]]
    if x[-1]==2: return [x[:-1]+(0,)*n]
    return [x[:-1]+((2,) if sq(len(x)) else (0,))*n]
def sample(r): return (1,)*r.randint(5,40)+(2,)*r.randint(0,3)
