import sys; sys.path.insert(0,'.')
sys.setrecursionlimit(20000)
from chainprog import *
import random
def scan(seed,N,cap,top,lim,minlen):
    rng=random.Random(seed); done=0; bad=[]
    while done<N:
        pr=prog(rng,0,2)
        if not any(x[0]=='loop' for x in pr): continue
        Ps=[]
        for n in range(1,11):
            q=run(pr,n)
            if q is None: break
            Ps.append(q)
        if len(Ps)<3 or len(Ps[-1])<=len(Ps[0]) or {l for l,_ in Ps[-1]}!={0,1,9}: continue
        done+=1
        Ps=[]
        for n in range(1,top+1):
            q=run(pr,n,cap)
            if q is None: break
            Ps.append(q)
        ok=False; un=0
        for b in range(1,len(Ps)):
            for a in range(b):
                try:
                    if covers(Ps[a],Ps[b],lim): ok=b+1;break
                except Out: un+=1
            if ok: break
        if not ok: bad.append((len(Ps),un,[len(p) for p in Ps],pr))
        elif ok>=9: print('late',ok,un)
    print(seed,'left',len(bad))
    for x in bad: print(x if len(str(x))<900 else x[:3])
scan(int(sys.argv[1]),6000,400,14,20000,0)
