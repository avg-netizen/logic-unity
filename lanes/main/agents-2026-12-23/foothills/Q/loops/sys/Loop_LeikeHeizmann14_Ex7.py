# LeikeHeizmann14-Ex7  
from loopdsl import loop
VARS,step,elements,order = loop('q:N z:Z',['q>0: q=q+z-1,z=-z'],['q>0,z<0,q+z<=1: 1', 'z<0,q+z>1,mod(q+z,2,0): q+z+1', 'z<0,q+z>1,mod(q+z,2,1): q+z', 'z==0: q', 'z>0,mod(q,2,0): q', 'z>0,mod(q,2,1): q+1'])
