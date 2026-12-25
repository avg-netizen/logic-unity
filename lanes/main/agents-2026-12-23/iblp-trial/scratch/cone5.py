"""five-row beginnings of tapes reached from D (calls m<=3 at limits, then cut behind row 5), against the open list of width-five-85/scratch/open85.txt"""
from inv import *
import re
def cut(t,k): return (t[0][:k],t[1][:k])
seen={cut(DD,5)}; todo=[cut(DD,5)]; reach=set(seen)
# for every beginning with k<=5 rows: call it, cut to 5 rows
while todo:
    t=todo.pop()
    c=B.case(t)
    if c=='zero' or len(t[0])<4: continue
    for m in ((0,1,2,3) if c=='limit' else (1,)):
        for k in (4,5):
            q=cut(tcall(t,m)[0],k)
            if q not in seen: seen.add(q); todo.append(q)
R={sh(t) for t in seen if len(t[0])==5}
print('five-row beginnings reached',len(R),'widest row',max(len(r) for t in seen for r in t[0]))
print(sorted(R))
