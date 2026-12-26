# x = 0 is the start mark: from (0,1) to any (x,y) with x = 1; then y counts down, and at each step one may restart y below 2y
VARS=2
def step(a,b,a2,b2): return (a2==a)&(b2+1==b) | (a2+1==a)&(b2<=2*b)
