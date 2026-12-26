# UrbanWST13-Fig1  
from loopdsl import loop
VARS,step,elements,order = loop('x:N',['x<=10,x>6: x=x+2', 'x<=6: x=x'],None)
