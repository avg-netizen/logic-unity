# LeeJonesBenAmram01-Ex5  
from loopdsl import loop
VARS,step,elements,order = loop('x:N y:N',['y>0,x<=0: x=y,y=y-1', 'y>0,x>0: x=y,y=x-1'],['x==0,y>0: 2*y-1', 'y>0,y<x: 2*y', 'x>0,y>=x: 2*x-1'])
