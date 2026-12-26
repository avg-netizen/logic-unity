# while true: either b := b-1, or a := a-1 and b := any number. Rank w.a + b
VARS=2
def step(a,b,a2,b2): return (a2==a)&(b2+1==b) | (a2+1==a)
