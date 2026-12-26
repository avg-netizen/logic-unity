# Outpost 27, bounds (2,1,1): pictures v (kinds 0,1 low; 3 = "one", directly in low rows; 2,3 = "two", directly in a "one") and w over v in the order
# (another point behind each, kinds raised from K = 1 on, contents of low points lifted, points inserted): is the value of w at least that of
# the word u without bounds whose picture is v? (Not of v itself: a picture may be greater than its u.)
#   python3 corner_order.py B/scratch R/scratch number seed
import sys,random
sys.dont_write_bytecode=True; sys.setrecursionlimit(20000)
sys.path[:0]=[sys.argv[1],sys.argv[2]]
from bounds2 import V, cmp, opow, add, allnf, bounds
random.seed(int(sys.argv[4])); B=V({1:'u',2:'u'},3); E=V({1:'u',2:1,3:1,4:0},5); R=random.random; C=random.choice
def f(w):
    t=()
    for i,X in w: t=add(t,(opow(0,E.val(X)),))
    return t
def back(X,o=False):
    """the word without bounds that v is the picture of (T = 2)"""
    r=()
    for k,Z in X:
        if k<2: r+=((k,back(Z)),)
        elif not o: r+=((2,back(Z,True)),)
        else: r+=((2,((2,()),)*(k-2)+back(Z)),)
    return r
def g(w):
    t=()
    for i,X in w: t=add(t,(opow(0,B.val(X)),))
    return t
def word(w,a=0,top=True):
    o=()
    for i,X in w: b=0 if top else a+i+1; o+=(b,)+word(X,b,False)
    return o
def ok(w):
    w=word(w); return w<(0,5) and bounds.std(w,5,{1:2,2:1,3:1,4:0})
def pic(mode,d):
    out=[]
    for _ in range(C((0,1,1,2)) if d else 0):
        if mode=='r': k=C((0,1,3)); out.append((k,pic('o' if k==3 else 'r',d-1)))
        elif mode=='o': k=C((0,1,2,3)); out.append((k,pic('r' if k<2 else 's',d-1)))
        else: k=C((0,1)); out.append((k,pic('r',d-1)))
    return tuple(out)
def anyw(d): return tuple((C((0,1,2,3)),anyw(d-1)) for _ in range(C((0,1,2)))) if d else ()
def up(X,q,mode):
    out=[]
    for k,Z in X:
        if R()<.2: out.append((C((0,1,2,3)),anyw(1)))
        low=k<=1; k2=C((1,2,3)) if k==1 and R()<.6 else k
        out+=[(k2,up(Z,k if low else None,0)),(k2,anyw(1))]
    out=tuple(out)
    while q is not None and R()<.4: p=C([p for p in (0,1,2,3) if p>=q]); out=anyw(1)+((p,out),(p,anyw(1)))
    return out
n=bad=nn=low=big=0; ex=[]   # values are only valid for words that are reached from 0 5
for _ in range(int(sys.argv[3])):
    v=((0,pic("r",3)),); w=((0,up(v[0][1],0,0)),)
    n+=1
    if not(ok(v) and ok(w)): continue
    x,y=f(v),f(w)
    nn+=v!=w
    ub=back(v)
    if bounds.std(word(ub),4,{1:99,2:99,3:0}) and allnf(g(ub)): low+=v!=w
    else: continue
    big+=cmp(x,y)>0
    if cmp(g(ub),y)>0: bad+=1; ex.append((v,w))
ex.sort(key=lambda p:len(str(p)))
print("pairs",n,"reached",nn,"of these with u reached without bounds",low,"u above w",bad,"v above w (allowed)",big,ex[:2])
