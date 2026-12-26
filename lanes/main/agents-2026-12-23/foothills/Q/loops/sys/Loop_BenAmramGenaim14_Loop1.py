# BenAmramGenaim14-Loop1  arXiv 1208.4041; x > 0 follows from the guard
from loopdsl import loop
VARS,step,elements,order = loop('x:N y:Z',['y<=x,x+y>=1: y=y-2*x+1'],None)
