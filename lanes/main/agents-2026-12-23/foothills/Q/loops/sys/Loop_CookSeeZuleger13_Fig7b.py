# CookSeeZuleger13-Fig7b  
from loopdsl import loop
VARS,step,elements,order = loop('x:N y:N z:N',['x>0,y>0,z>0: x=x-1', 'x>0,y>0,z>0: y=y-1,z=?', 'x>0,y>0,z>0: z=z-1,x=?'],['x>0,y==1,z==1: 0,0,x', 'x>0,y>0,z>0,y+z>2: y-1,z-1,x-1'])
