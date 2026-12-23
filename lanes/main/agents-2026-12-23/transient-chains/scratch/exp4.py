"""Longest chains from four rows: how long the images get within a minute in total."""
from bp import *
import time
S=[(((0,1,2,3,4),2),((2,4,5),1)),(((2,3,4),1),((0,1,3,4,5),2)),(((2,3,4),1),((2,4,5),1)),(((0,1,3,4),1),((2,4,5),1))]
for rs in S:
    p=base+rs;t0=time.time();k=0;m=0;marks=[]
    while time.time()-t0<14:
        c=case(p)
        if c in('zero','limit'):break
        p=M(p) if c=='M' else p[:-1]
        k+=1
        if len(p)>m:
            m=len(p)
            if not marks or m>1.8*marks[-1][1]: marks.append((k,m))
    print(rs,'moves',k,'longest',m,'last case',case(p),marks,flush=True)
