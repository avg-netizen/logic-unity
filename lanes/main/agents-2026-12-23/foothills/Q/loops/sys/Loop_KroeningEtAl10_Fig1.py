# KroeningEtAl10-Fig1  started on natural numbers
from loopdsl import loop
VARS,step,elements,order = loop('x:N',['x<255,mod(x,2,1): x=x-1', 'x<255,mod(x,2,0): x=x+2'],None)
