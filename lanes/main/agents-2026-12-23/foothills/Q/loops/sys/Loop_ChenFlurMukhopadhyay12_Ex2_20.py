# ChenFlurMukhopadhyay12-Ex2.20  
from loopdsl import loop
VARS,step,elements,order = loop('x:N y:N',['x>y,y>=1,y<=2: x=x-y,y=?'],['x>y,y==1: x-1', 'x>y,y==2: x-2'])
