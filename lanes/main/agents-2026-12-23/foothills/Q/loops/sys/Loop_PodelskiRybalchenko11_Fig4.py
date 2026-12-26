# PodelskiRybalchenko11-Fig4  
from loopdsl import loop
VARS,step,elements,order = loop('x:N y:N',['x>0,y>0: x=x-1,y=?', 'x>0,y>0: y=y-1'],['x==1,y>0: 0,y', 'x>1,y>0: x-1,y-1'])
