# known example of a loop with two branches: while x>0, y>0: (x,y) := (x-1,x) or (y-2,x+1)
VARS=2
def step(x,y,x2,y2): return (x>0)&(y>0)&((x2+1==x)&(y2==x) | (x2+2==y)&(y2==x+1))
