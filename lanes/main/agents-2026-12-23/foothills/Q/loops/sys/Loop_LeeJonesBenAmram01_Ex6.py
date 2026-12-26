# LeeJonesBenAmram01-Ex6  l: 0 = f, 1 = g
from loopdsl import loop
VARS,step,elements,order = loop('l:N a:N b:N',['l==0,b<=0: l=1,b=0', 'l==0,b>0: a=a+1,b=b-1', 'l==1,a>0: a=a-1,b=b+1'],['l==0: a+2*b+1', 'l==1: a'])
