# BenAmramGenaim14-Case2  arXiv 1208.4041
from loopdsl import loop
VARS,step,elements,order = loop('x:N',['4*x>=1: x=?,5*x_<=2*x+1,5*x_>=2*x-3'],None)
