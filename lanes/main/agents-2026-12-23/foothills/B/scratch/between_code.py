# Test of the code of RoadFootBetween (one kind s with bound 1, no bound at the others) against lane D's map:
# the coded words, read in the system without bounds by D's map, must keep the order of the words.
#   python3 between_code.py u,1,u L       or  .. u,1,u rnd count maxlength seed
import sys, os
sys.dont_write_bytecode=True
here=os.path.dirname(os.path.abspath(__file__)); R=os.path.join(here,'../../R/scratch')
sys.path[:0]=[here,R]; sys.argv.insert(1,here)
import swallow3 as S3, bounds, wordterm as T
from ladder import forest
a=sys.argv; b=[x if x=='u' else int(x) for x in a[2].split(',')]; s=b.index(1)+1; N=len(b)+2
tau=lambda k: k if k<=s else k-1
pi=((s,((s,()),)),)
def c(X,g):          # X a tuple of (kind, contents); g: contents of the ground (or a kind other than s)
    o=list(pi) if g else []
    for q,(j,Y) in enumerate(X):
        y=c(Y,j!=s)
        if g or j<s: o.append((tau(j),y))
        else: o.append((s,((s-1,c(X[:q],True)+((tau(j),y),)),)))
    return tuple(o)
tup=lambda L: tuple((k,tup(R)) for k,R in L)
m={i:99 if x=='u' else x for i,x in enumerate(b+[0],1)}
W=sorted(S3.sample(N,m,*map(int,a[4:7])) if a[3]=='rnd' else bounds.words(N,int(a[3]),m))
M=S3.Map(['u']*(len(b)-1)); V=[M.C(c(tup(T.kinds(forest(w))),True),0) for w in W]
bad=[(x,y) for x,y,p,q in zip(W,W[1:],V,V[1:]) if S3.S.cmp(p,q)>=0]
print("code for",a[2],"words",len(W),"longest",max(map(len,W)),"not increasing",len(bad),bad[:4])
