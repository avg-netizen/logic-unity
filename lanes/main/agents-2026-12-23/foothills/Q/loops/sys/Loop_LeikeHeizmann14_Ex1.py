# LeikeHeizmann14-Ex1  
from loopdsl import loop
VARS,step,elements = loop('q:N y:Z',['q>0,y>0: q=q-y-1', 'q>0,y<=0: q=q+y-1'])
