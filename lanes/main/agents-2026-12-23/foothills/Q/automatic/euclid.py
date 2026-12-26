# subtract the smaller number from the larger one, until one is 0
VARS=2
def step(a,b,a2,b2): return (a>0)&(b>0)&((a>=b)&(a2==a-b)&(b2==b) | (a<b)&(a2==a)&(b2==b-a))
