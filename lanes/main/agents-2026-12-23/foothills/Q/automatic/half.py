# x := x/2 rounded down, while x>0. Rank = number of binary digits
VARS=1
def step(x,y): return (x>0)&(2*y<=x)&(x<2*y+2)
