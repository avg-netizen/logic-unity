# Random long words for reachtwo.py.   python3 reachrand.py B-scratch m full count maxlen seed
import sys, random, collections
sys.dont_write_bytecode=True
sys.path.insert(0,sys.argv[1])
import reachtwo as T
from ladder import step
def sample(cnt,ml,rnd):
    S=set()
    while len(S)<cnt:
        w=tuple(range(0,2*rnd.randint(3,7),2))
        for _ in range(rnd.randint(2,25)):
            y=step(w,rnd.choice((1,2,2,3)),99) if w[-1] else w[:-1]
            y=y[:rnd.randint(max(1,len(y)//2),len(y))][:ml]
            if len(y)<3: break
            w=y; S.add(w)
    return S
if __name__=="__main__":
    m,full,cnt,ml,seed=[int(x) for x in sys.argv[2:7]]
    T.M,T.FULL=m,full
    W=sorted(sample(cnt,ml,random.Random(seed))); C=[T.code(w) for w in W]
    bad=[(a,b) for a,b,x,y in zip(W,W[1:],C,C[1:]) if x>=y]
    lim=[(w,c) for w,c in zip(W,C) if len(c)<=600]; ns=[(w,c) for w,c in lim if not T.std(c,3,m)]
    print("m",m,"extra",full,"words",len(W),"length",sorted(collections.Counter(map(len,W)).items()),"longest code",max(map(len,C)),"tested",len(lim),"order wrong",len(bad),bad[:1],"not standard",len(ns),sorted(ns,key=lambda p:len(p[0]))[:3],flush=True)
