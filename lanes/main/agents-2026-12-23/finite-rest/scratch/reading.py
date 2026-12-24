#!/usr/bin/env python3
"""reading.py: do sources with the same rows R_0 have the same value p⟨0⟩? Program of audit-mixed/scratch/sec2.py (from the text of PROOF.md)."""
import sys,os,random,collections
S=os.path.dirname(os.path.abspath(__file__));f=os.path.join(S,'../../audit-mixed/scratch/sec2.py')
sys.argv=['sec2.py','none'];T={'__file__':f};exec(open(f).read().split("if sys.argv[1]=='gen':")[0],T)
rows,comp,ecmp=T['rows'],T['comp'],T['ecmp']
r=random.Random(3);A=['s'];seen={'s'}
def add(p):
    if p not in seen: seen.add(p);A.append(p)
def words(d,n):
    if n==0: return [()]
    return [w+(x,) for w in words(d,n-1) for x in range(d+n-1)]
B=['s',('r','s'),('r',('r','s'))]
for a in B:
    for b in B: add(('m',a,b,(),()))
C=A+B+[('r',x) for x in A if x!='s']
for a in C[:12]:
    add(a)
    for b in C[:12]:
        add(('m',a,b,(),()));add(('r',('m',a,b,(),())))
        for k in B+[('m','s','s',(),())]:
            for w in words(1,1)+words(1,2)+words(1,3): add(('m',a,b,(k,),w))
for _ in range(6000): add(T['rnd'](r,4))
G=collections.defaultdict(list)
for p in A:
    U=rows(0,p)
    if len(U)<4000: G[tuple(U)].append(p)
same=[g for g in G.values() if len(g)>1]
bad=[(p,g[0]) for g in same for p in g[1:] if comp(p,0)!=comp(g[0],0)]
print('sources',sum(map(len,G.values())),'different tapes',len(G),'tapes with several sources',len(same),'pairs with the same rows and different value',len(bad),bad[:2])
