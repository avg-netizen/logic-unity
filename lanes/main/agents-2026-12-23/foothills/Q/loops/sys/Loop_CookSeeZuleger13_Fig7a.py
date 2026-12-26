# CookSeeZuleger13-Fig7a  
from loopdsl import loop
VARS,step,elements,order = loop('x:N y:N d:N',['x>0,y>0,d>0: x=x-1,d=?', 'x>0,y>0,d>0: x=?,y=y-1,d=d-1'],['x>0,y==1,d>0: 0,x', 'x==1,y>1,d==1: 0,1', 'x==1,y>1,d>1: y-1,0', 'x>1,y>1,d>0: y-1,x-1'])
