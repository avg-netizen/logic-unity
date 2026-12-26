# LeikeHeizmannWST14-Ex9  x := x/2
from loopdsl import loop
VARS,step,elements,order = loop('x:N',['x>0: x=?,2*x_<=x,x<=2*x_+1'],None)
