# Velroyen  
from loopdsl import loop
VARS,step,elements,order = loop('x:Z',['x>=-5,x<0: x=-5', 'x>30,x<=35: x=35', 'x>0,x<=30: x=x-1', '(x<-5)|(x>35): x=0'],None)
