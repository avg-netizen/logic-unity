from lev import *
import itertools,sys
def multi(M,ab):
    s=level('B B R N3 K4',5,M); t=5; T=[5]
    for a,b in ab:
        s,t=up(s,t,st_pairs(a)); s=level(s,t,b); T.append(t)
    return s,T
def ok(s): return member(mk(s))[0]
def best(M,avals):   # greedy: for given stuff sizes the largest numbers of pairs
    ab=[]
    for a in avals:
        b=0
        if not ok(multi(M,ab+[(a,0)])[0]): return None
        while ok(multi(M,ab+[(a,b+1)])[0]): b+=1
        ab.append((a,b))
    return ab
if __name__=='__main__':
    for M,av in ((3,(1,)),(4,(1,1)),(5,(1,1)),(5,(2,1)),(6,(1,1,1)),(6,(2,1,1)),(6,(2,2)),(7,(2,2,2))):
        ab=best(M,av); print('M',M,'a',av,'ab',ab, nr(multi(M,ab)[0]) if ab else '')
    s,T=multi(6,best(6,(1,1,1))) if best(6,(1,1,1)) else multi(5,best(5,(1,1)))
    z=nr(s); print(T,z,'kids',kids(mk(s))[-10:])
    for t in T:
        x=s+' S%d,%d'%(t,z); k=kids(mk(x)); print(t,len(k or []),(k or [])[-14:])
        if k:
            for u in T:
                y=x+' S%d,%d'%(u,z+1)
                if ok(y): print('    then',u,len(kids(mk(y)) or []))
