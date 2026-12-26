# PodelskiRybalchenkoVMCAI04-Ex2  x shifted by 1
from loopdsl import loop
VARS,step,elements,order = loop('x:N',['x>=1: x=13-2*x'],None)
