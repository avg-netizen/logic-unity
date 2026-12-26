# AliasDarteFeautrierGonnord10-speedpldi4  
from loopdsl import loop
VARS,step,elements,order = loop('i:N m:N',['m>0,i>0,i<m: i=i-1', 'm>0,i>=m: i=i-m'],None)
