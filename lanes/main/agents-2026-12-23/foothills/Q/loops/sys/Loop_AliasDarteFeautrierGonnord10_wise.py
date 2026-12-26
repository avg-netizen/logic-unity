# AliasDarteFeautrierGonnord10-wise  
from loopdsl import loop
VARS,step,elements,order = loop('x:N y:N',['x>y+2: y=y+1', 'y>x+2: x=x+1'],['x>y+2: x-y-2', 'y>x+2: y-x-2'])
