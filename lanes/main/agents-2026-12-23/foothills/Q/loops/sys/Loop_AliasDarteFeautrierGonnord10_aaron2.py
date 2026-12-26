# AliasDarteFeautrierGonnord10-aaron2  x shifted by 1; y and t natural
from loopdsl import loop
VARS,step,elements,order = loop('x:N y:N t:N',['x>y: x=x-1-t', 'x>y: y=y+1+t'],None)
