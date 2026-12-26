# Bound 1 for kind 1, none for kind 2, start 0 4: words -> terms of C^2(F) (nested twice).  python3 swallow1.py B-scratch L
# Entries are kept in a falling list; a greater entry removes the smaller ones before it (sum of ordinals).
import sys, functools
sys.dont_write_bytecode=True
sys.path.insert(0,sys.argv[1])
import wordterm as T, bounds
from ladder import forest
S,mk=T.S,T.mk
PT=lambda i:('p',i)
MK,M1=mk(1,0,PT(3),PT(4)),mk(1,0,PT(3),PT(5))      # above all c(p2, level 0); marks points of kind 2 on the ground
def build(E,two=False):
    I=[]
    for e in E:
        while I and S.cmp(I[-1],e)<0: I.pop()
        I.append(e)
    t=None
    for e in I: t=mk(1,0,e,t) if t else mk(1,0,e,mk(1,0,M1 if two else PT(0),e))
    return t or (M1 if two else mk(1,0,PT(0),PT(1)))
tag=lambda i,x: mk(1,0,('p',i+1),x)
@functools.lru_cache(None)
def C0(L):
    """contents of the ground, collapsed to level 0"""
    return ('t',0,build([tag(0,C0(R)) if k==0 else tag(1,E1(k,R)) if k==1 else mk(1,0,MK,E1(k,R)) for k,R in L]))
def E1(k,R):
    """a point of kind k on the ground, contents R: level 1"""
    o=[]
    for q,(j,U) in enumerate(R):
        if j==0: o.append(tag(0,C0(U)))
        elif j==1 or k==1:            # a leaf of kind 1 here passes the point and reaches the ground; kind 2 in kind 1 stops
            v=C0(R[:q]+((j,U),)) if j==2 or any(l>0 for l,_ in U) else C0(U)
            o.append(tag(1,v))
        else: o.append(tag(2,deep(U,R[:q])))
    return build(o,k==2)
def deep(U,P):
    """contents U of a point of kind 2 whose parent has kind 2 and holds P before it"""
    o=[]
    for q,(j,X) in enumerate(U):
        if j==2: o.append(tag(2,deep(X,U[:q])))
        elif j==1: o.append(tag(0,C0(P+((2,U),)))); break    # from here on all counts in what the parent holds
        else: o.append(tag(0,C0(X)))
    return build(o)
def check(W,name):
    W=sorted(W); V=[C0(T.kinds(forest(w))) for w in W]
    bad=sorted([(x,y) for x,y,p,q in zip(W,W[1:],V,V[1:]) if S.cmp(p,q)>=0],key=lambda p:(max(map(len,p)),p))
    print(name,"words",len(W),"longest",max(map(len,W)),"wrong",len(bad),bad[:3],flush=True)
def sample(m,cnt,ml,seed):
    import random
    r=random.Random(seed); A=set()
    while len(A)<cnt:
        w=(0,4)
        for _ in range(r.randint(3,40)):
            w=bounds.step(w,r.choice((2,2,3,4)),m) if w[-1] else w[:-1]
            w=w[:r.randint(max(1,(2*len(w))//3),len(w))][:ml]
            if len(w)<4: break
            A.add(w)
    return A
if __name__=="__main__":
    # bounds of kinds 1, 2 as numbers (99 = none), then length; or  .. rnd count maxlength seed
    a=sys.argv; m={1:int(a[2]),2:int(a[3]),3:0}; n="bounds %s,%s start 0 4"%(a[2],a[3])
    if a[4]=='rnd': check(sample(m,*map(int,a[5:8])),n+" random")
    else: check(bounds.words(4,int(a[4]),m),n)
