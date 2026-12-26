# CookSeeZuleger13-Fig1  
from loopdsl import loop
VARS,step,elements,order = loop('x:N y:N',['x>0,y>0: x=x-1', 'x>0,y>0: x=?,y=y-1'],['x>0,y==1: 0,x', 'x>0,y>1: y-1,x-1'])
