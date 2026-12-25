import sys,time,faulthandler
faulthandler.dump_traceback_later(25,exit=True)
from r1add import *
for c in range(1,6):
    for d in (0,1,2,3):
        if c+d<=5:
            t=time.time(); n=len(ords(c,d)); print(c,d,n,round(time.time()-t,2),flush=True)
