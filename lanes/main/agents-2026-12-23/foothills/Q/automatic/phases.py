# while x>0: (x,y) := (x+y, y-1) if y>0, else (x-1, 0)
VARS=2
def step(x,y,x2,y2): return (x>0)&((y>0)&(x2==x+y)&(y2+1==y) | (y==0)&(x2+1==x)&(y2==0))
