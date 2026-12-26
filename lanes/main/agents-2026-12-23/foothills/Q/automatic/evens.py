# (a,b) -> (a-1, any EVEN number) or (a,b-1): the family has gaps
import proveorder as P
VARS=2
def step(a,b,a2,b2): return (a2==a)&(b2+1==b) | (a2+1==a)&P.mod(b2+0*a,2,0)
