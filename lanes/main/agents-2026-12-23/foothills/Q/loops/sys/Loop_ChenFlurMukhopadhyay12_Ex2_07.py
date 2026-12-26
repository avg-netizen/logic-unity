# ChenFlurMukhopadhyay12-Ex2.07  
from loopdsl import loop
VARS,step,elements = loop('x:N y:N',['x>0,x<y: x=2*x,y=y+1'])
