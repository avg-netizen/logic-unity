# LeeJonesBenAmram01-Ex4  
from loopdsl import loop
VARS,step,elements,order = loop('m:N n:N r:N',['r>0: n=r-1,r=n', 'r<=0,n>0: m=r,n=n-1,r=m'],['(r==n)|(r==n+1): n+r', '(r<n)|(r>n+1): m+n+r'])
