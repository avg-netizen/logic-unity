# cycle-normal.py N [VERSION, default 3]: table 0 -> 1 -> 2 -> 0 (leaf 1 passes 1, leaf 2 passes 2, leaf 3 passes 0). No ordinals.
# Order: rows as written, first difference, kind first, then contents (a leaf i is i with empty contents). Every call falls in it.
# Standard: reachable from a row 3 3 ... 3. Decided by steering: from t > s go to the first call t[n] >= s.
# Compares the standard rows with a condition that can be read off the row (good).
import sys
from functools import lru_cache
sys.setrecursionlimit(1000000)
P={1:1,2:2,3:0}
# a leaf is (i,()), and () is the least contents, so tuples of Python compare exactly in this order
def path(r):
    c=[]
    while r[-1][1]: c.append((r[:-1],r[-1][0])); r=r[-1][1]
    return c,r[:-1],r[-1][0]
def plug(c,X):
    for S,k in reversed(c): X=S+((k,X),)
    return X
def call(r,n):
    c,S,i=path(r)
    if i==0:
        if not c: return S
        Q,j=c[-1]; return plug(c[:-1],Q+((j,S),)*(n+1))
    a=len(c)
    while a and c[a-1][1]==P[i]: a-=1
    X=S
    for _ in range(n): X=S+((i-1,plug(c[a:],X)),)
    return plug(c,X)
def size(r): return sum(1+size(X) for _,X in r)
def show(r): return ''.join(str(k)+('('+show(X)+')' if X else '') for k,X in r)
def standard(s):
    t=((3,()),)*(len(s)+1); m=size(s)+2
    while t!=s:
        for n in range(m+1):
            y=call(t,n)
            if y>=s: break
            if n and y==call(t,n-1): return False
        else: return False
        if size(y)>4000: return None
        t=y
    return True
@lru_cache(None)
def rows(n): return ((),) if n==0 else tuple(p+((k,X),) for m in range(n) for p in rows(m) for X in rows(n-1-m) for k in ((0,1,2,3) if not X else (0,1,2)))
# version 1
def good1(r,out=()):
    # out: the enclosing points from outside, as pairs (row up to the point without it, kind).
    # (a) in each row no point is greater than the one before it; (b) the contents X of a point of kind j are less than the row, up to this point,
    # in which leaf j+1 would stop here: go outwards through the points that leaf j+1 passes.
    for n,(j,X) in enumerate(r):
        if n and r[n]>r[n-1]: return False
        if X:
            if j==3: return False
            a=len(out)
            while a and out[a-1][1]==P[j+1]: a-=1
            if not X<plug(out[a:],r[:n+1]): return False
            if not good1(X,out+((r[:n],j),)): return False
    return True
# version 2
def good2(r,outs=((),)):
    # outs: possible surroundings of the row r, each from outside inwards as pairs (row up to the point without it, kind).
    # (a) in each row no point is greater than the one before it; (b) the contents X of a point of kind j are less than the row R, up to this point,
    # in which leaf j+1 would stop here: go outwards through the points that leaf j+1 passes. X began as a copy of such an R, so the points
    # inside X may be judged where they stand, or with X in the place of R.
    for n,(j,X) in enumerate(r):
        if n and r[n]>r[n-1]: return False
        if X:
            if j==3: return False
            new=set()
            for out in outs:
                a=len(out)
                while a and out[a-1][1]==P[j+1]: a-=1
                if X<plug(out[a:],r[:n+1]): new|={out+((r[:n],j),),out[:a]}
            if not new or not good2(X,tuple(new)): return False
    return True
# version 3
def good(r,out=(),ref=()):
    # out: the points around the row r, from outside inwards, as pairs (row up to the point without it, kind).
    # (a) in each row no point is greater than the one before it; (b) the contents X of a point of kind j are less than R = the row, up to this point,
    # in which leaf j+1 would stop here: go outwards through the points that leaf j+1 passes.
    # X began as a copy of such an R. So inside X, compared with ref = R: what is before the first difference is free, and if the first difference
    # is j(Y) against j(Y') with Y < Y', then only the inside of Y is judged, compared with Y'. Everything behind is judged by (b) where it stands.
    eq=True
    for n,(j,X) in enumerate(r):
        if n and r[n]>r[n-1]: return False
        if eq and n<len(ref):
            if r[n]==ref[n]: continue
            eq=False
            if ref[n][0]==j and X<ref[n][1]:
                if not good(X,out+((r[:n],j),),ref[n][1]): return False
                continue
        eq=False
        if X:
            if j==3: return False
            a=len(out)
            while a and out[a-1][1]==P[j+1]: a-=1
            R=plug(out[a:],r[:n+1])
            if not X<R or not good(X,out+((r[:n],j),),R): return False
    return True
if __name__=='__main__':
    N=int(sys.argv[1]); good=(good1,good2,good)[int(sys.argv[2])-1] if len(sys.argv)>2 else good
    for n in range(N+1):
        a=b=0; d1=[]; d2=[]; calls=0; e=[]
        for r in rows(n):
            g=good(r); a+=g
            if n<=6:
                t=standard(r); b+=t is True
                if g and not t: d1.append(r)
                if t and not g: d2.append(r)
            if g and r:
                for m in range(4):
                    y=call(r,m); calls+=1
                    if not y<r or not good(y): e.append((r,y))
        print(n,'points: rows',len(rows(n)),'good',a,'standard',b if n<=6 else '-','| good, not standard',len(d1),[show(r) for r in d1[:12]],'| standard, not good',len(d2),[show(r) for r in d2[:12]],'| calls from good rows',calls,'not good or not falling',len(e),[(show(x),show(y)) for x,y in e[:4]],flush=True)
