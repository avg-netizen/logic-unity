# PodelskiRybalchenko04-Fig2  CHOICE
from loopdsl import loop
VARS,step,elements,order = loop('x:N y:N',['x>0,y>0: x=x-1,y=x', 'x>0,y>0: x=y-2,y=x+1'],None)
