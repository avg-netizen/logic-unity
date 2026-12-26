# ChenFlurMukhopadhyay12-Ex1.05  o <= 0: the loop ends
from loopdsl import loop
VARS,step,elements,order = loop('x:N o:N',['x>0,2*x<=o: o=x,x=?'],None)
