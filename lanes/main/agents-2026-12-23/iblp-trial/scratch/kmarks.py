"""kmarks.py seed seconds cap: (K) in every diagram reached from D: the point after a mark b in its row is b+1.   And at completions: a mark b of a copied row with trace t, v=t[-2]:
sizes |rec(b)| against |rec(v)| (0 = no completion), and whether the next point is as small as possible."""
import time; from inv import *; import inv,iblp
cnt=collections.Counter(); ex={}
old=iblp.markc
def watch(X,book,r):
    for b in r[2]:
        t=iblp.tr(X,r,b)
        if not t or len(t)<2: continue
        v=t[-2]; q=len(book[v-1]); s=len(book[b-1]); nx=r[1][r[1].index(b)+1]
        k=('sizes','both 0' if q==s==0 else 'equal' if q==s else 'rec(v)=0, rec(b)>0' if q==0 else 'other','next=b+|rec b|+1' if nx==b+s+1 else 'next larger'); cnt[k]+=1
        if k not in ex or len(X)<ex[k][0]: ex[k]=(len(X),shX(X[3:]),'row',r,'trace',t,'rec',q,s)
    return old(X,book,r)
iblp.markc=watch; inv.markc=watch
seed,sec,cap=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]); rng=random.Random(seed); t0=time.time(); n=0
while time.time()-t0<sec:
    X=rd(DD)
    for s in range(400):
        if len(X)<4: break
        if rng.random()<.25: X=X[:rng.randrange(max(4,len(X)-6),len(X)+1)]
        Y=iblp.expandX(X,rng.choice((1,1,1,2))); X=Y[:cap]; n+=1
        if s%3==0:
            for i,r in enumerate(X,1):
                for b in r[2]:
                    k=r[1].index(b); cnt['K',r[1][k+1]==b+1,'last mark' if k==len(r[1])-2 else 'inner']+=1
                    if r[1][k+1]!=b+1 and ('K' not in ex or i<ex['K'][0]): ex['K']=(i,shX(X[3:i]),b,r)
print('steps',n); [print(k,v) for k,v in sorted(cnt.items(),key=str)]; [print(k,str(v)[:800]) for k,v in ex.items() if 'both 0' not in k and 'equal' not in k]
