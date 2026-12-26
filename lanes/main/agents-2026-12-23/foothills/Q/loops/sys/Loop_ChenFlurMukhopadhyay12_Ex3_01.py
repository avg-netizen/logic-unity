# ChenFlurMukhopadhyay12-Ex3.01  started on natural numbers
from loopdsl import loop
VARS,step,elements,order = loop('x:N y:N z:N',['x<y: x=x+1,y=z'],['x<y,x+1>=z: 1', 'x<y,x+1<z: z-x'])
