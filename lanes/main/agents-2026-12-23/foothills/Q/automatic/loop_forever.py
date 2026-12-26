# a control: b := b-1, or a := a-1 and b := any. But from (0,b) one may go to (1,0) if b > 3: not all runs end
VARS=2
def step(a,b,a2,b2): return (a2==a)&(b2+1==b) | (a2+1==a) | (a==0)&(b>3)&(a2==1)&(b2==0)
