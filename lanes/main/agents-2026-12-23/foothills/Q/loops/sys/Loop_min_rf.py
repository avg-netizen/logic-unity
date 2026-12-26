# min_rf  
from loopdsl import loop
VARS,step,elements,order = loop('x:N y:N',['x>0,y>0,x>y: x=y-1,y=x+y', 'x>0,y>0,x<=y: x=x-1,y=x+y', 'x>0,y>0,x>y: x=x+y,y=y-1', 'x>0,y>0,x<=y: x=x+y,y=x-1'],['x<=y: x', 'y<x: y'])
