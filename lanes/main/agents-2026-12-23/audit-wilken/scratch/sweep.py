import sys,itertools,random; sys.path.insert(0,'.')
from small import *
from functools import cmp_to_key
random.seed(7)
# all ordinals of size <= n (number of theta symbols), principals up to level 3
P={}; A={0:[Z]}
MAX=int(sys.argv[1]) if len(sys.argv)>1 else 7
for n in range(1,MAX+1):
    P[n]=[((i,x),) for x in A[n-1] for i in range(0,4) if (not x or x[0][0]<=i+1)]
    A[n]=[]
    for k in range(1,n+1):
        for p in P[k]:
            for x in A[n-k]:
                if not x or cmpp(p[0],x[0])>=0: A[n].append(p+x)
eps=[p for n in P for p in P[n] if p[0][0]==0 and iseps(p)]
prin=[p for n in P for p in P[n] if p[0][0]==0]
cnt=[x for n in A for x in A[n] if (not x or x[0][0]==0)]
SVO=th(((1,mulp(Om(1),W)),))   # theta(Om1^omega)
print('ordinals below 1^inf:',len(cnt),'principals',len(prin),'epsilon',len(eps),'of them below SVO',sum(lt(e,SVO) for e in eps),'below BHO',sum(lt(e,BHO) for e in eps),flush=True)
# 1. o(ts a)=a, printed and repaired
bad={'printed':[], 'repaired':[]}
for a in prin:
    s=ts(ONE,a)
    for nm,cv in (('printed',mts),('repaired',lexcov)):
        try: ok=o(s,cv)==a
        except AssertionError as e: ok=False
        if not ok: bad[nm].append(a)
print('o(ts a)=a fails: printed',len(bad['printed']),'repaired',len(bad['repaired']),'of',len(prin),flush=True)
# 2. order of kappa, wall+1 = next kappa, on sorted countables
xs=sorted(cnt,key=cmp_to_key(cmp))
kv=[kap((),x) for x in xs]; wv=[wall(x) for x in xs]
print('kappa increasing',all(lt(kv[i],kv[i+1]) for i in range(len(xs)-1)),'| wall<next kappa',all(lt(wv[i],kv[i+1]) for i in range(len(xs)-1)),
 '| kappa(x+1)=wall(x)+1',all(kap((),add(x,ONE))==add(wall(x),ONE) for x in xs),'of',len(xs),flush=True)
# 3. printed and repaired agree on kappa and wall
df=[x for x in xs if kap((),x,mts)!=kap((),x) or wall(x,mts)!=wall(x)]
print('kappa/wall printed != repaired:',len(df),'| below BHO',sum(lt(x,BHO) for x in df),flush=True)
# 4. TS sequences over small terms: o strictly increasing for both
T=[]
for a in eps:
    m=mu(a)
    for b in prin:
        if b!=ONE and le(b,m): T.append((a,b))
        if iseps(b) and lt(a,b) and le(b,m):
            for c in prin:
                if c!=ONE and le(c,mu(b)): T.append((a,b,c))
T=T if len(T)<60000 else random.sample(T,60000)
key=cmp_to_key(lambda s,u:0 if s==u else (-1 if lexlt(s,u) else 1))
T.sort(key=key)
for nm,cv in (('printed',mts),('repaired',lexcov)):
    v=[o(s,cv) for s in T]
    bi=sum(not lt(v[i],v[i+1]) for i in range(len(T)-1)); inv=sum(ts(ONE,x)!=s for x,s in zip(v,T))
    print(nm,'sequences',len(T),'length 3:',sum(len(s)==3 for s in T),'| order failures',bi,'| ts(o s)!=s',inv,flush=True)
