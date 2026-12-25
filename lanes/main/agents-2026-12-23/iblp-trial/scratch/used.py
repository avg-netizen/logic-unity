"""used.py seed seconds cap: in diagrams reached from D, marks b of rows r whose next point is not b+1.  What does row b+1 say?
Also the clause of Def. 10(b): at every copy, marks with v<p: is lim(v)<min?  and what the next p-steps look like."""
import time; from inv import *
cnt=collections.Counter(); ex={}
seed,sec,cap=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]); rng=random.Random(seed); t0=time.time(); n=0
while time.time()-t0<sec:
    X=rd(DD)
    for s in range(400):
        if len(X)<4: break
        if rng.random()<.25: X=X[:rng.randrange(max(4,len(X)-6),len(X)+1)]
        Y=expandX(X,rng.choice((1,1,1,2))); X=Y[:cap]; n+=1
        if s%3: continue
        for i,r in enumerate(X,1):
            for b in r[2]:
                k=r[1].index(b)
                if r[1][k+1]==b+1: cnt['next is b+1']+=1; continue
                t=tr(X,r,b); R=X[b]                     # row b+1
                if b not in R[1]: key='b not in row b+1'
                elif b not in R[2]: key='b not marked in row b+1'
                else:
                    u=tr(X,R,b); key='same source' if u[-1]==t[-1] else 'larger source, trace %d of %d'%(len(u),len(t)) if u[-1]>t[-1] else 'smaller'
                cnt['next larger',key]+=1
                if key not in ex or i<ex[key][0]: ex[key]=(i,shX(X[3:i]),b,t,'row b+1',R)
print('steps',n); [print(k,v) for k,v in sorted(cnt.items(),key=str)]; [print(k,str(v)[-420:]) for k,v in ex.items()]
