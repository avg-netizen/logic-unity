# Unlimited reach coded with reach m = 2 (FOR-B.md): words with jumps <= 2 (kinds 0, 1).
#   python3 reachtwo.py B-scratch L m full     all standard words of the unlimited system below (0,3), length <= L: their codes are
#   standard for the bound m and increase; full = 0: control, the code without the extra leaves; full = 1: with them
# Depth of a kind-1 point = number of kind-1 points from the next kind-0 point below up to it. Kind-1 leaves of depth <= m+1 reach
# the kind-0 point anyway. Code: a point of depth >= m+1 whose contents hold a point of kind 1 gets a leaf of kind 1 behind it; a point
# F(A 0(Q) ...) of depth >= m+1 is announced by a copy of its parent with F(A 1()) 0(Q) at the end.
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,sys.argv[1])
from ladder import step, forest
from onto import std as _s
def kinds(L): return tuple((j-1,kinds(S)) for j,S in L)
def letters(F,base):
    o=()
    for k,X in F: o+=(base+k+1,)+letters(X,base+k+1)
    return o
def words(N,L):
    lay=[(0,)]; al=[(0,)]
    for r in range(L-1):
        lay=[w+(a,) for w in lay for a in range(0,w[-1]+N) if w+(a,)<(0,N) and std(w+(a,),N,99)]
        al+=lay
    return al
def std(x,N,m):
    w=(0,N); 
    while w>x:
        if w[-1]==0: w=w[:-1]; 
        else:
            n=1; y=None
            while True:
                y=step(w,n,m)
                if y[:len(x)]>=x or len(y)>2*len(x)+60: break
                n+=1
            # only the first len(x)+1 letters matter below; cut (calls with fewer copies take letters away)
            w=y[:len(x)+1] if y[:len(x)]>=x else y
        if w<x: return False
    return w==x
M=2; FULL=1
class N:
    """the contents, as coded so far, of a point of depth d (d = 0: a point of kind 0); p: the node below"""
    def __init__(s,d,p): s.d=d; s.p=p; s.acc=(); s.seen=[]
    def put(s,A,zs):
        """add a point of kind 1 with coded kind-1 contents A and then the points zs of kind 0 (not coded). Returns the coding used
        for the contents of points of kind 0 at this place."""
        cod=low
        if FULL and s.d>=M and zs:
            p=s.p; Q=(1,)+letters(zs[0][1],0)
            if not p.seen or Q>p.seen[-1][0]:            # announce Q
                H=s.acc+((1,A+((1,()),)),)
                c=p.put(H,(zs[0],)); base=p.acc[:-1]
                p.seen.append((Q,lambda X: base+((1,H+((0,c(X)),)),)))
            def cod(X):                                  # the first announcement that is not smaller
                q=(1,)+letters(X,0)
                return next(f for Q1,f in p.seen if Q1>=q)(X)
        s.acc+=((1,A+tuple((0,cod(z[1])) for z in zs)),)
        return cod
    def read(s,X):
        """put the source contents X (kind-1 points only) in"""
        for n,(k,Y) in enumerate(X):
            c=N(s.d+1,s); c.read([q for q in Y if q[0]==1])
            s.put(c.acc,tuple(q for q in Y if q[0]==0))
            nx=X[n+1] if n+1<len(X) else (0,())
            if FULL and s.d>=M and any(q[0]==1 for q in Y) and nx[1]==(): s.acc+=((1,()),)
def low(X):          # contents of a kind-0 point
    n=N(0,None); 
    i=0
    while i<len(X):
        if X[i][0]==0: n.acc+=((0,low(X[i][1])),); i+=1
        else:
            j=i
            while j<len(X) and X[j][0]==1: j+=1
            n.read(X[i:j]); i=j
    return n.acc
def code(w): return letters(low(kinds(forest(w))),-1)
if __name__=="__main__":
    L,M,FULL=[int(x) for x in sys.argv[2:5]]
    W=sorted(words(3,L)); C=[code(w) for w in W]
    bad=[(a,b,x,y) for a,b,x,y in zip(W,W[1:],C,C[1:]) if x>=y]; ns=[(w,c) for w,c in zip(W,C) if not std(c,3,M)]
    print("L",L,"m",M,"extra",FULL,"words",len(W),"longest code",max(map(len,C)),"order wrong",len(bad),bad[:2],"not standard",len(ns),sorted(ns,key=lambda p:len(p[0]))[:4],flush=True)
