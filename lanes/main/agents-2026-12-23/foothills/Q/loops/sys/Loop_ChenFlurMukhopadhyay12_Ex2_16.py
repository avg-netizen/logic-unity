# ChenFlurMukhopadhyay12-Ex2.16  
from loopdsl import loop
VARS,step,elements,order = loop('x:N y:N',['x>0: x=y,y=y-1'],['x>0: y+1'])
