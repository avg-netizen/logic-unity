from tops2 import *
import itertools,sys
def run(ms):
    s,T=build(ms); z0=len(s.split()); top=T[-1]
    print(ms,T,z0,'in cone',member(mk(s))[0])
    def lab(js,zs=None):
        r=s; n=z0
        for j in js: r+=' S%d,%d'%(T[j],n); n+=1
        return r
    m=len(T)
    for js in ([m-1],[m-1,m-1],[m-1]*3,[m-1,0],[m-1,0,0],[m-1,m-2]):
        x=lab(js); print(js,member(mk(x))[0],kids(mk(x)))
    def tree(items):
        r=s; n=z0
        for ch in items:
            r+=' S%d,%d'%(top,z0); n+=1; p=n
            for c in ch: r+=' S%d,%d'%(T[c],p); n+=1
        return r
    ok=[(x,y) for x in itertools.product(range(m),repeat=2) for y in itertools.product(range(m),repeat=2) if member(mk(tree([x,y])))[0]]
    print(len(ok),[k for k in ok][:60])
for ms in ([3,1],[4,2,0]): run(ms)
