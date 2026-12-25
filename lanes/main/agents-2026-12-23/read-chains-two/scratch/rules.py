"""Laws under the rules (D1), (D2), (U) of chains-two/NOTE.md 2.2, indecomposable points only.
N is stood in for by a finite prefix with marks 'good'; new points are above it.
In (U) the point a must be there at stage m (without this the laws fail: seed 1792).
Relations of a copy as written in ../NOTE.md. Checks all laws of Def. 5.6 (4-7), continuity,
(I1), and that relations from non-good points of N never reach new points."""
import random, sys
def laws(o, r):
    n=len(o)
    R1=lambda i,j: i==j or (o[i],o[j]) in r[1]
    R2=lambda i,j: i==j or (o[i],o[j]) in r[2]
    for i in range(n):
        for j in range(i+1,n):
            if R2(i,j) and not R1(i,j): return '2<1'
            for k in range(j+1,n):
                if R1(i,j) and R1(j,k) and not R1(i,k): return 't1'
                if R2(i,j) and R2(j,k) and not R2(i,k): return 't2'
                if R1(i,k) and not R1(i,j): return 'r1'
                if R2(i,k) and R1(j,k) and not R2(i,j): return 'r2'
    return None
def rnd(n,q,rng):
    # random structure with the laws, by rejection from random forests closed under the laws
    while True:
        o=list(range(n)); r={1:set(),2:set()}
        for i in range(n):
            e=rng.randint(i,n-1)
            for j in range(i+1,e+1): r[1].add((i,j))
        ch=True
        r[2]={p for p in r[1] if rng.random()<q}
        for _ in range(50):
            f=laws(o,r)
            if f is None: return o,r
            # repair by adding
            for i in range(n):
                for j in range(i+1,n):
                    for k in range(j+1,n):
                        for h in (1,2):
                            if (i,j) in r[h] and (j,k) in r[h]: r[h].add((i,k))
                        if (i,k) in r[1]: r[1].add((i,j))
                        if (i,k) in r[2] and (j,k) in r[1]: r[2].add((i,j))
            r[1]|=r[2]
def run(seed,steps):
    rng=random.Random(seed); n=rng.randint(3,6); o,r=rnd(n,rng.choice([.3,.6,.9]),rng)
    # prefix N: cut c; good = points of N with <=1 to all later; demand non-good have no relation across
    cuts=[c for c in range(0,n) if all(((x,y) not in r[1]) or all((x,z) in r[1] for z in range(x+1,n)) for x in range(c) for y in range(c,n))]
    c=rng.choice(cuts); N=set(range(c)); good={x for x in N if all((x,z) in r[1] for z in range(x+1,n))}
    born={x:0 for x in o}; new=n; cnt={'D1':0,'D2':0,'U':0}
    for t in range(1,steps+1):
        pos={x:i for i,x in enumerate(o)}
        pairs=[(k,a,b) for k in (1,2) for (a,b) in r[k] if a not in N]
        if not pairs: return cnt
        k,a,b=rng.choice(pairs); ia,ib=pos[a],pos[b]
        up = k==2 and rng.random()<.6
        o0=list(o); add={1:set(),2:set()}
        if up:
            m=rng.randint(born[a],t-1); W=[x for x in o[:ia] if born[x]>m and rng.random()<.6]
            P=[x for x in o[:ia] if born[x]<=m]
            if not W: continue
            # W above P is not required by the rule for all w; the note puts W above P: enforce
            W=[w for w in W if all(pos[p]<pos[w] for p in P)]
            if not W: continue
            mp={w:new+i for i,w in enumerate(W)}; new+=len(W)
            for w in W:
                for z in o[:ib]:
                    if z==b: continue
                    if (z,b) in r[1]: add[1].add((z,mp[w]))
                    if any((z==p or (z,p) in r[2]) and (p,w) in r[2] for p in P): add[2].add((z,mp[w]))
                for w2 in W:
                    for h in (1,2):
                        if (w,w2) in r[h]: add[h].add((mp[w],mp[w2]))
            o=o[:ib]+[mp[w] for w in W]+o[ib:]; cnt['U']+=1
            tgt=b
        else:
            Y=[y for y in o[ia:ib] if rng.random()<.7]
            if not Y: continue
            mp={y:new+i for i,y in enumerate(Y)}; new+=len(Y)
            for y in Y:
                for h in (1,2):
                    for z in o[:ia]:
                        if (z,y) in r[h]: add[h].add((z,mp[y]))
                    for y2 in Y:
                        if (y,y2) in r[h]: add[h].add((mp[y],mp[y2]))
                if k==2 and (y,b) in r[1]:
                    for z in o[ia:]:
                        if z==a or (a,z) in r[1]: add[1].add((mp[y],z))
            o=o[:ia]+[mp[y] for y in Y]+o[ia:]; cnt['D%d'%k]+=1
            tgt=a
        r={h:r[h]|add[h] for h in (1,2)}
        for v in mp.values(): born[v]=t
        f=laws(o,r); assert f is None,(seed,t,f,up,k)
        V=set(mp.values())
        for h in (1,2):
            for (x,y) in add[h]:
                if y in V and x not in V: assert (x,tgt) in r[h],('cont',seed,h)
                if x in N: assert x in good,('nongood',seed)
        for g in good:
            for v in V: assert (g,v) in r[1],('I1',seed)
        if len(o)>45: break
    return cnt
tot={'D1':0,'D2':0,'U':0}
for s in range(int(sys.argv[1])):
    c=run(s,14)
    for k in c: tot[k]+=c[k]
print('no failure',tot)
