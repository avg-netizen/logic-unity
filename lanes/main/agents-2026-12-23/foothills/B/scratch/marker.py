"""The map q: contents of points of kind 1 get one more leaf of kind 1 behind their last child of kind 1.  Test with the values of late.py:
value for m = 2 of q(w) is at least the value of w without a bound (= m large).  python3 marker.py N L"""
import sys
from late import *
def q(b,F):
    if not F: return ()
    S,(k,X)=F[:-1],F[-1]
    if k==0: return q(b,S)+((0,q(False,X)),)
    return q(False,S)+((1,q(True,X)),)+(((1,()),) if b else ())
if __name__=="__main__":
    N,L=int(sys.argv[1]),int(sys.argv[2])
    W=words(N,60,L); lo=eq=0
    v2=V(2); vi=V(60)
    for w in W:
        F=kinds(forest(w)); c=cmp(v2.A(q(False,F)),vi.A(F)); lo+=c<0; eq+=c==0
    print("words",len(W),"lower",lo,"equal",eq)
