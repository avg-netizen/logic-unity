# GulavaniGulwani08-Fig1a  started on natural numbers
from loopdsl import loop
VARS,step,elements,order = loop('x:N y:N z:N',['x<y,z>x: x=x+1', 'x<y,z<=x: z=z+1'],None)
