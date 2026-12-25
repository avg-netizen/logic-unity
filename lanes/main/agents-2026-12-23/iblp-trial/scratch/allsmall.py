"""all pairs (T,X) met from D, p_start or p_init (tapes up to cap rows, at most lim pairs); arbitrary valid tapes with 5 rows as a control"""
from inv import *
cap,lim=int(sys.argv[1]),int(sys.argv[2])
def closure(s):
    seen=set();st=collections.deque([Pair(s)]);cnt=collections.Counter();ex=[]
    while st and len(seen)<lim:
        P=st.popleft(); key_=(P.t,P.X)
        if key_ in seen: continue
        seen.add(key_); c=B.case(P.t)
        if c=='zero': continue
        for m in ((0,1,2) if c=='limit' else (1,)):
            if len(tcall(P.t,m)[0][0])>cap: cnt['cut off']+=1; continue
            Q,why=answer(P,m,0); b=check(Q) if Q else [why]
            cnt[c,'FAIL' if b else 'ok']+=1
            if b: ex.append((len(P.t[0]),str(b),sh(P.t),shX(P.X[3:])))
            else: st.append(Q)
    return seen,cnt,ex
for nme,s in(('D',DD),('p_start',B.P_START),('p_init',B.P_INIT)):
    seen,cnt,ex=closure(s); print(nme,'pairs',len(seen),'tapes',len({a for a,b in seen}),dict(cnt)); [print('  ',e) for e in sorted(ex)[:2]]
import itertools
Z=[B.ZERO]
for i in (3,4,5):
    Z=[(t[0]+(p+(i,i+1),),t[1]+(l,)) for t in Z for k in range(1,i) for p in itertools.combinations(range(i),k) for l in ([(k+2)//2] if k%2 else ([1] if k==2 else [(k+2)//2-1,(k+2)//2]))]
rng=random.Random(3);tot=collections.Counter();e=[]
for t in Z:
    w,k,P,d=run(t,rng,60,40); tot[w]+=1
    if w not in('end','long','steps'): e.append((k,len(P.t[0]),w,sh(P.t) if P.t[0][:3]==S[0] else B.show(P.t),str(d[1])[:80]))
print('control, all tapes with 5 rows:',len(Z),dict(tot)); [print('  ',x) for x in sorted(e)[:5]]
