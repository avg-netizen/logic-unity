# LeikeHeizmann15-Ex4.21  arXiv 1503.00193
from loopdsl import loop
VARS,step,elements,order = loop('a:N b:N',['a>0: a=a-1', 'b>0: b=b-1'],[': a+b'])
