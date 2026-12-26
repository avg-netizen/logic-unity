# BradleyMannaSipma05-Fig1  gcd
from loopdsl import loop
VARS,step,elements,order = loop('x:N y:N',['x>0,y>0,x>y: x=x-y', 'x>0,y>0,y>x: y=y-x'],None)
