# LeikeHeizmann14-Fig1  
from loopdsl import loop
VARS,step,elements = loop('q:N y:Z',['q>0: q=q-y,y=y+1'])
