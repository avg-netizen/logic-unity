# two heaps, make one of them smaller (rank = a+b)
VARS=2
def step(a,b,a2,b2): return (a2<a)&(b2==b) | (a2==a)&(b2<b)
