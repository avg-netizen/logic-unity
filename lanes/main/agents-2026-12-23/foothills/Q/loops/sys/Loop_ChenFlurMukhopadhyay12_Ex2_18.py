# ChenFlurMukhopadhyay12-Ex2.18  
from loopdsl import loop
VARS,step,elements,order = loop('x:N y:Z',['x>0: x=x+y-5,y=-2*y'],None)
