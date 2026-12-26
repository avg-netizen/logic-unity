# CookSeeZuleger13-Fig8b  
from loopdsl import loop
VARS,step,elements,order = loop('x:Z M:N',['M>0,x>M: x=0', 'M>0,x<M: x=x+1'],['M>0,x<=M: M-x', 'M>0,x>M: M+1'])
