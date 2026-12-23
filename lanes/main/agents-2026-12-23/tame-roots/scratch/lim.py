from un import *
limR=base+(((0,1,2,3,4),2),((3,4,5),1),((0,2,4,5,6),2))
import re,subprocess
def s_(r): return len(r[0])==5 and r[0][:3]==(0,1,2)
def k_(r): return len(r[0])==3 and r[0][1]==r[0][0]+1 and r[0][0]>=3
def go(R,ms):
    seen={}
    for m in ms:
        p=step(R,m)
        while p is not None and p not in seen:
            seen[p]=rank(p);p=step(p,0) if case(p)!='zero' else None
    return seen
