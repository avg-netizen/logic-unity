# BenAmramGenaim17-Ex4  arXiv 1703.07547
from loopdsl import loop
VARS,step,elements,order = loop('x:N y:N',['x>=1,y>=1,x>=y,4*y>=x: x=2*x,y=3*y'],['y>0,x<=4*y,x>=y,2*x<3*y: 1', 'y>0,x<=4*y,2*x>=3*y,4*x<9*y: 2', 'y>0,x<=4*y,4*x>=9*y,8*x<27*y: 3', 'y>0,x<=4*y,8*x>=27*y: 4'])
