# ChenFlurMukhopadhyay12-Ex2.21  
from loopdsl import loop
VARS,step,elements,order = loop('x:N y:Z',['x>0: x=x+y,y=-1-y'],['y>=0: 2*x', 'y<0,x+y>=0: 2*x+2*y+1', 'x>0,x+y<0: 1'])
