# least2: branch and bound; a branch is cut only if one of its tapes alone already reaches the best value found (theorem least_sum).
from least import *
import least as L_
L_.CAP=130
@functools.lru_cache(None)
def al(d,c,m,k):
    try: return alone(d,c,m,k)
    except Cap: return alone(0,129,m,k)     # w^2 has at least that many exposures here: a lower bound
def least2(s,k,best=None,first=None):
    b=[best,None]
    def go(s,k,o,first=None):
        live=[i for i,(d,c,m) in enumerate(s) if d or c]
        if not live:
            t=total(k,s)
            if b[0] is None or t<b[0]: b[0]=t; b[1]=o
            return
        if b[0] is not None and any(not al(*t,k)<b[0] for t in s): return
        live.sort(key=lambda i:(-s[i][0],-s[i][1]))
        for i in live if first is None else [first]:
            d,c,m=s[i]; q=k+m
            try: t=settle(s[:i]+((d,c,ZERO),)+s[i+1:],q)
            except Cap:
                assert b[0] is not None and b[0]<alone(0,129,ZERO,q); continue
            go(t,q,o+[i])
    go(settle(s,k),k,[],first); return b
if __name__=='__main__':
    import time
    for m1,t,cs in ((1,1,range(6,14)),(1,2,range(6,14)),(2,1,(15,16,17,18)),(2,2,(30,31,32,33,34))):
        for c in cs:
            t0=time.time(); s=((1,0,num(m1)),(0,c,num(t)))
            try: a=least2(s,ZERO,first=0); b=least2(s,ZERO,first=1)
            except AssertionError: print('w^2+%d , w%d+%d'%(m1,c,t),'open'); continue
            print('w^2+%d , w%d+%d'%(m1,c,t),'first w^2' if a[0]<b[0] else 'first w%d'%c if b[0]<a[0] else 'equal',''.join(map(str,a[1])),''.join(map(str,b[1])),round(time.time()-t0,1),flush=True)
