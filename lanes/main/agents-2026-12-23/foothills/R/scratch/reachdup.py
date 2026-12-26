# Aimed test for reachtwo.py: a sibling is repeated with small changes (the case in which an earlier form of the code failed).
#   python3 reachdup.py B-scratch count maxlen seed
import sys, random
sys.dont_write_bytecode=True
sys.path.insert(0,sys.argv[1])
import reachtwo as T
from reachrand import sample
from ladder import step
T.M,T.FULL=2,1
cnt,ml,seed=[int(x) for x in sys.argv[2:5]]; rnd=random.Random(seed); S=set()
base=[w for w in sample(cnt,9,rnd) if len(w)>4]
while len(S)<cnt:
    w=rnd.choice(base)
    for _ in range(rnd.randint(1,2)):
        i=rnd.randrange(1,len(w)); b=w[i:]
        if min(b)<b[0]: continue
        w=(w+b)[:ml]                                  # repeat the last block from letter i on
        if w[-1]>0 and rnd.random()<.6: w=(step(w,2,99))[:rnd.randint(len(w)-1,len(w)+3)]
    if len(w)>9 and T.std(w,3,99): S.add(w)
W=sorted(S); C=[T.code(w) for w in W]; o=sum(x>=y for x,y in zip(C,C[1:])); k=[(w,c) for w,c in zip(W,C) if len(c)<=900]
ns=[w for w,c in k if not T.std(c,3,2)]
import zlib
print("words",len(W),"sum",zlib.crc32(repr(W).encode()),"length",min(map(len,W)),"to",max(map(len,W)),"longest code",max(map(len,C)),"tested",len(k),"order wrong",o,"not standard",len(ns),sorted(ns,key=len)[:3],flush=True)
