"""pmarks.py seed seconds cap: diagrams reached from D (steps op X n, cuts).  For each row r, mark b with trace t_0>...>t_j=theta (v=t_{j-1}):
(P) for i<j-1: z=lim(t_i) has q(z)=t_{i+1}, this is a mark of z, and its source in z is >= theta.  Counted: equal or larger.   (M3=) lim(v) = the point after theta in row r."""
import time; from inv import *
cnt=collections.Counter(); ex={}
def lim(r): return r[1][-r[0]]
def test(X):
    for i,r in enumerate(X,1):
        for b in r[2]:
            t=tr(X,r,b)
            if not t or len(t)<2: cnt['no trace']+=1; continue
            th=t[-1]; x=r[1][r[1].index(b)-r[0]+1]; cnt['M3=',lim(X[t[-2]-1])==x]+=1; cnt['trace length',len(t)]+=1
            for a in range(len(t)-2):
                z=lim(X[t[a]-1]); R=X[z-1]; v=t[a+1]
                if R[1][-2]!=v: k='q(z)!=v'
                elif v not in R[2]: k='not marked'
                else:
                    u=tr(X,R,v); k='no trace in z' if not u else 'source equal' if u[-1]==th else 'source larger' if u[-1]>th else 'source smaller'
                    if k=='source larger': cnt['larger: next',u[-1]==t[a+2]]+=1
                cnt['P',k]+=1
                if k not in('source equal',) and (k not in ex or i<ex[k][0]): ex[k]=(i,shX(X[:i]),'b',b,'trace',t,'z',z,R)
seed,sec,cap=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]); rng=random.Random(seed); t0=time.time(); n=0
while time.time()-t0<sec:
    X=rd(DD)
    for s in range(400):
        if len(X)<4: break
        if len(X)>cap or rng.random()<.25: X=X[:rng.randrange(max(4,len(X)-6),len(X)+1)]
        if len(X)>cap: X=X[:cap]
        m=rng.choice((1,1,1,2)); Y=expandX(X,m) 
        if Y is None: print('undefined'); break
        if piv(X[-1])>0 and rng.random()<.2: Y=Y[:len(X)]
        X=Y[:cap]; n+=1
        if s%3==0: test(X)
print('steps',n); [print(k,v) for k,v in sorted(cnt.items(),key=str)]; [print(k,str(v)[:700]) for k,v in ex.items()]
