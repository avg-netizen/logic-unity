# BenAmram10-Ex2.3  
from loopdsl import loop
VARS,step,elements,order = loop('x:N y:N z:N',['x>0,y>0,z>0,y>x: y=z,x=?,z=?,(z_+1==x_)|((x_==0)&(z_==0))', 'x>0,y>0,z>0,y<=x: z=z-1,x=?,y=?,(y_+1==x_)|((x_==0)&(y_==0))'],None)
