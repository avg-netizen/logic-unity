"""laws.py: the laws of values used in the proof of Theorem A, for all moves in random recognized sources: a < e; b <= e, and b < e if the sum is not empty; the sum is <= (e,0); a link after a link: ok by valtest.py."""
import star as S
from star import comp,ecmp
import skel
sc=skel.T['scmp'];n=bad=eq=0;seen=set()
def go(e):
    global n,bad,eq
    if e==0 or e in seen: return
    seen.add(e);l,a,b,c=e;n+=1
    ok=ecmp(a,e)<0 and ecmp(b,e)<=0 and (not c or ecmp(b,e)<0) and sc(c,((e,()),))<=0
    eq+=any(o is not None and ecmp(o,e)==0 for o,_ in c)
    if not ok: bad+=1;print('law fails',e)
    go(a);go(b);[go(o) for o,_ in c if o is not None]
for s in range(40,46):
    for q in S.deep(s,2500,6,600)+S.sources(s,2500,6,600): go(comp(q,0))
print('moves',n,'laws fail',bad,'move equivalent to a kid',eq)
