# CookSeeZuleger13-Fig8a  
from loopdsl import loop
VARS,step,elements,order = loop('x:Z',['x>0: x=x-1', 'x<0: x=x+1'],['x>=0: x', 'x<0: -x'])
