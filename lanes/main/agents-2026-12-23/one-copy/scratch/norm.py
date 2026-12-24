# norm.py: rules 1, 2, 3 and 5 by program up to a limit tape or the base; the number of uses of rule 3
from rules import *
import re
def rd(s): return [(tuple(map(int,a.split(','))),int(b)) for a,b in re.findall(r'\(([\d,]+)\)/(\d+)',s)]
def wr(P): return ''.join('(%s)/%d'%(','.join(map(str,r)),l) for r,l in P)
memo={}
def norm(P,steps=3000,rows=150):
    P=list(P); c=0; k0=wr(P)
    if k0 in memo: return memo[k0]
    for _ in range(steps):
        k=rule(P)
        if k==1: r=('0',c); break
        if k==4: r=(wr(P),c); break
        if k==3: c+=1
        P=call(P)
        if len(P)>rows: r=None; break
    else: r=None
    memo[k0]=r; return r
