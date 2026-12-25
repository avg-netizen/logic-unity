"""Lemmas 3 and 4 inside the sets S_F with several depths: S_F is made from E by 1 to 4 cuts with trees of chosen right depths; then its quotients are tested.
cut: members are exactly the trees of S_F without a node (Q1,q) with t1 <= Q1, rd q >= rd t2.  quot: value down, each element coded, order of codes implies ls."""
import sys, random
from collections import Counter
from labrank import *
def spine(rng,r):                                        # a tree with right depth r
    t=None
    for _ in range(r): t=(rt(rng,rng.choice([0,0,1,2])),t)
    return t
def inside(t1,r,x): return x is not None and (ls(t1,x[0]) and rd(x[1])>=r or inside(t1,r,x[0]) or inside(t1,r,x[1]))
def run(rounds,seed):
    c=Counter(); shapes=Counter()
    for k in range(rounds):
        rng=random.Random(seed+k)
        pool=[(rt(rng,rng.randint(0,3)),spine(rng,rng.randint(0,4))) for _ in range(60)]+[grow(rng,rng.randint(1,7)) for _ in range(60)]
        X=SF(None)
        for _ in range(rng.randint(1,4)):
            m=[x for x in pool if x[0] is not None and X.has(x)]
            if not m: break
            t=rng.choice(m); old=X; X=old.cut(t); c['cuts']+=1; c['cut not down']+=not lt(X.val,old.val)
            for x in pool:
                c['members']+=1; c['cut wrong']+=X.has(x)!=(old.has(x) and not inside(t[0],rd(t[1]),x))
        ds=len({a.val for a in X.mid+[X.tail]}) if X.m is not None else 0; shapes[ds]+=1
        m=[x for x in pool if X.has(x)]
        for t in rng.sample(m,min(4,len(m))):
            Y=X.quot(t)[0]; c['quotients']+=1; c['quotient not down']+=not lt(Y.val,X.val)
            el=[x for x in m if not ls(t,x)][:40]; cs=[Y.enc(x) for x in el]; c['coded']+=len(el)
            for x,a in zip(el,cs):
                for y,b in zip(el,cs):
                    if Y.obj.le(a,b): c['code pairs']+=1; c['pairs without ls']+=not ls(x,y)
            if el:
                u=rng.choice(el); V=Y.quot(u)[0]; c['second quotient not down']+=not lt(V.val,Y.val)
                for x in el:
                    if not ls(u,x): V.enc(x); c['coded twice']+=1
    return dict(c),'different values among the depths:',dict(shapes)
print(*run(int(sys.argv[1]),int(sys.argv[2])),flush=True)
