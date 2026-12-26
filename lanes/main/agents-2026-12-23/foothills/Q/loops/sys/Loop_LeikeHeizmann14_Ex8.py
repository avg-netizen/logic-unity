# LeikeHeizmann14-Ex8  y <= 0 all alike
from loopdsl import loop
VARS,step,elements,order = loop('q:N y:N',['q>0,y>0: y=0,q=?', 'q>0,y<=0: y=y-1,q=q-1'],['q>0,y>0: 1,0', 'q>0,y==0: 0,q'])
