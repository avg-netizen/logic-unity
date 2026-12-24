# low.py: lower bounds: which tapes of known rank are reached (then rank >= , or > if at least one call) ; and implications between the open tapes.
import sys,collections,json
exec(open('sort1.py').read().split('res={}')[0])
from under import *
V={'w^w':101,'w^w+1':102,'w^w*2':103,'w^(w*2)':104,'w^(w^w)':105,'e_0':106,'N7':107,'>=C':108}
val=lambda v: V[v] if v in V else (int(v) if v.isdigit() and int(v)<101 else (100 if v.isdigit() else -1))
srcs=[(val(small[t]),small[t],X[t]) for t in small if small[t] not in('?','exists') and val(small[t])>0]
srcs+=[(1,'1',S),(101,'w^w',S+[((2,3,4,5),1)])]
srcs.sort(key=lambda x:-x[0]); st2=start(2)
runs={}
for t in O:
    P=X[t]; L=[P]
    for k in range(6):
        if rule(P) in(1,4): break
        P=call(P); L.append(P)
    runs[t]=[(k,Q) for k,Q in enumerate(L) if stable(Q)]
low={}
for t in O:
    b=None
    for v,n,T in srcs:
        if not stable(T): continue
        for k,Q in runs[t][:2]:
            r=rc(Q,T,3000)
            if r is not None and r!='limit': b=(n,show(T)[22:],k,r); break
        if b: break
    s2=any(rc(Q,st2,3000) not in (None,'limit') for k,Q in runs[t])
    low[t]=b; print(t[22:],'| reaches',b,'| starter 2:',s2)
imp=collections.defaultdict(set)
for a in O:
    for b in O:
        if a==b: continue
        ok=False
        for k,Q in runs[a][:1]:
            for j,T in runs[b]:
                r=rc(Q,T,3000)
                if r is not None and r!='limit': ok=True; break
        if ok: imp[a].add(b)
print('implications:',sum(map(len,imp.values())))
known={t for t in O if any(t.endswith(x) and '0,1,2,3,4/2' in t for x in ['0,1,4,5/1 2,4,5,6/1','0,1,4,5/1 3,4,5,6/1','0,1,2,4,5/2 2,3,5,6/1',' 3,4,5/1 0,1,4,5,6/2','0,1,3,4,5/2 4,5,6/1','0,1,3,4,5/2 3,4,5,6/1','0,1,3,4,5/2 2,3,4,5,6/2'])}
print(len(known),'with a rank by a theorem')
more={b for a in known for b in imp[a]}-known; print('further ones reached from these:',[x[22:] for x in more])
U=[t for t in O if t not in known and t not in more]
# condensation
R={a:{a}|imp[a] for a in U}
ch=True
while ch:
    ch=False
    for a in U:
        n=set(R[a])
        for b in list(R[a]):
            if b in R: n|=R[b]
        if n!=R[a]: R[a]=n; ch=True
cls={}
for a in U: cls.setdefault(frozenset(b for b in U if b in R[a] and a in R[b]),0)
top=[c for c in cls if not any(next(iter(c)) in R[b] and b not in c for b in U)]
print(len(U),'open;',len(cls),'classes of mutual implication;',len(top),'not implied by another open one')
for c in sorted(cls,key=lambda c:sorted(c)): print('  top ' if c in top else '      ',[x[22:] for x in sorted(c)],'<=',len({frozenset(b) for b in cls if next(iter(c)) in R[next(iter(b))] and b!=c}))
