# ChenFlurMukhopadhyay12-Ex2.01  
from loopdsl import loop
VARS,step,elements = loop('x:N y:Z',['x>0: x=x+y,y=y-1'])
