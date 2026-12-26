# ChenFlurMukhopadhyay12-Ex1.02  
from loopdsl import loop
VARS,step,elements,order = loop('x:N o:Z',['x>0,x<100,x>=2*o+10: o=x,x=?'],['x>0,x<100,x>=2*o+10,x>=45: 1', 'x<45,x>=18,x>=2*o+10: 2', 'x<18,x>=4,x>=2*o+10: 3', 'x<4,x>0,x>=2*o+10: 4'])
