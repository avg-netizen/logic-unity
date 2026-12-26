# lowering an odd a sets b to anything, lowering an even a keeps b
import proveorder as P
VARS=2
def step(a,b,a2,b2): return (a2==a)&(b2+1==b) | (a2+1==a)&P.mod(a+0*b,2,1) | (a2+1==a)&(b2==b)
