"""hunt.py seed seconds cap: random walks from D, p_start, p_init with changing habits; statistics on how far the diagram differs from the tape"""
import time; from inv import *
seed,sec,cap=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]); rng=random.Random(seed); t0=time.time()
cnt=collections.Counter(); calls=collections.Counter(); mx=[0,0,0,0]; fails=[]
while time.time()-t0<sec:
    nme,s=rng.choice((('D',DD),('D',DD),('p_start',B.P_START),('p_init',B.P_INIT))); P=Pair(s); w=rng.choice((.05,.2,.4)); two=rng.choice((.05,.3,.6)); k=0
    while True:
        c=B.case(P.t)
        if c=='zero': cnt[nme,'end']+=1; break
        m=1 if c!='limit' else 0 if rng.random()<w else 3 if rng.random()<.05 else 2 if rng.random()<two else 1
        if len(tcall(P.t,m)[0][0])>cap:
            if c=='limit': m=0
            else: cnt[nme,'too long']+=1; break     # start anew
        Q,why=answer(P,m,0); b=None
        if Q:
            v=[Q.pi[i] for i in sorted(Q.pi)]
            if any(x>=y for x,y in zip(v,v[1:])) or v[-1]>len(Q.X): b=['pi']
            else: b=check(Q)
        if Q is None or b:
            cnt[nme,'FAIL']+=1; fails.append((len(P.t[0]),nme,k,why or b,sh(P.t),shX(P.X[3:]))); break
        extra=len(Q.X)-len(Q.t[0]); calls[c,'extra' if any(len(Q.block(i))>1 for i in Q.pi) else 'equal rows']+=1
        mx=[max(mx[0],extra),max(mx[1],max(len(Q.block(i)) for i in Q.pi)),max(mx[2],k),max(mx[3],len(Q.X))]; P=Q;k+=1
        if k>3000: cnt[nme,'3000 calls']+=1; break
print('seed',seed,dict(cnt)); print('calls checked',dict(calls)); print('most extra rows, longest block, most calls, longest diagram',mx)
for f in sorted(fails)[:3]: print('FAIL',f)
