# (a,b): take away a small ball, or exchange a large one for any number of small ones
VARS=2
def step(a,b,a2,b2): return (a2==a)&(b2+1==b) | (a2+1==a)&(b2>=b)
