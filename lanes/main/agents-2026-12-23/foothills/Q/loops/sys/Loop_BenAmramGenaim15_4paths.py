# BenAmramGenaim15-4paths  arXiv 1504.05018; variables shifted by 1
from loopdsl import loop
VARS,step,elements,order = loop('x:N y:N z:N',['x>0: x=?,x_<x', 'x>0,z>0: x=?,x_<x,z=?,z_<z', 'y>0,z>0: y=?,y_<y,z=?,z_<z', 'y>0: y=?,y_<y'],[': x+y'])
