# AliasDarteFeautrierGonnord10-cousot9  
from loopdsl import loop
VARS,step,elements,order = loop('i:N j:N N:N',['i>0,j>0: j=j-1', 'i>0,j<=0: j=N,i=i-1'],None)
