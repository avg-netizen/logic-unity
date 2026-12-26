# UrbanMine14-Fig3  
from loopdsl import loop
VARS,step,elements,order = loop('x:Z y:N',['x>0,y>0: x=x-1,y=?', 'x>0,y>0: y=y-1', 'x<0,y>0: x=x+1', 'x<0,y>0: y=y-1,x=?'],['x==1,y>0: 0,0,y', 'x>1,y>0: 0,x-1,y-1', 'x<0,y==1: 0,0,-x', 'x<0,y>1: 1,y-2,-x-1'])
