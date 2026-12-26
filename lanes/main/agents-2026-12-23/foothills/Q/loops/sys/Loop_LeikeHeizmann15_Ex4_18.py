# LeikeHeizmann15-Ex4.18  arXiv 1503.00193
from loopdsl import loop
VARS,step,elements,order = loop('a:N b:N',['a>0,b>5: b=b-1', 'a>0,b>0: a=a-1,b=?,b_>0'],['a==1,b>0,b<=5: 0,1', 'a==1,b>5: 0,b-4', 'a>1,b>0,b<=5: a-1,0', 'a>1,b>5: a-1,b-5'])
