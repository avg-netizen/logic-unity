# least.py: the least number of rows (after the stem) of a reading with u units, by the recursion for lengths alone; with a kid; at level k
from functools import lru_cache
def tab(m,U):
    best={0:5}
    for u in range(1,U+1):
        c=[]
        for p in range(u):
            for q in range(u-p):
                l=m+4+best[p]+best[q]
                @lru_cache(None)
                def kids(r): return 0 if r==0 else min(l+best[x]+kids(r-1-x) for x in range(r))
                c.append(best[p]+l+kids(u-1-p-q))
        best[u]=min(c)
    return best
for m in range(1,201):
    b=tab(m,6); l=m+4+10
    assert b[1]==19+m and b[2]==33+2*m and b[3]==47+3*m and b[4]>b[3] and b[5]>b[4] and b[6]>b[5]
    assert 5+l+(l+5)==38+2*m   # one kid, the seed: the least with a link is this + 1; other bases or kids need 3 units
print('least rows: 1 unit 19+m, 2 units 33+2m, 3 units 47+3m, one kid 38+2m; more units more rows (m<=200)')
