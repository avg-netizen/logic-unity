# ChenFlurMukhopadhyay12-Ex2.13  
from loopdsl import loop
VARS,step,elements,order = loop('x:Z y:Z',['x>y: x=y-x,y=y+1'],['x>y,x>=-1: 1', 'x>y,x<-1,y>=2*x+1: 2*x-2*y', 'x<-1,y<2*x+1: -2*x-1'])
