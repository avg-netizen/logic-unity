# LeeJonesBenAmram01-Ex3  Ackermann: calls, the inner value arbitrary
from loopdsl import loop
VARS,step,elements,order = loop('m:N n:N',['m>0,n<=0: m=m-1,n=1', 'm>0,n>0: n=n-1', 'm>0,n>0: m=m-1,n=?'],['m==1: 0,n+1', 'm==2,n==0: 0,3', 'm>2,n==0: m-2,1', 'm>1,n>0: m-1,n-1'])
