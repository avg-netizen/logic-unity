from walk import *
import collections,sys
L=int(sys.argv[1]); W=walk(L); S=set(W); pos={P:-i for i,P in enumerate(W)}
kids=collections.defaultdict(list)
for P in S:
    if len(P)>2: kids[P[:-1]].append(P)
sh=lambda P:kind(P).split()[-1]
mx=collections.Counter(); ex={}
new=collections.Counter()
viol=[]
for P,K in list(kids.items()):
    K.sort(key=lambda Q:pos[Q])
    names=[sh(Q) for Q in K]
    for i,Q in enumerate(K):
        if len(Q)>=L: continue
        d=len(kids[Q])-i
        if d>mx[len(Q)]: mx[len(Q)]=d; ex[len(Q)]=(kind(Q),names,[sh(x) for x in kids[Q]])
        smaller=set(names[:i+1])
        extra=[sh(x) for x in kids[Q] if sh(x) not in smaller]
        new[len(extra)]+=1
        n=len(Q)
        old=[e for e in extra if str(n) not in e and e not in('R','V')]
        if old: viol.append((kind(Q),names,[sh(x) for x in kids[Q]],old))
print(mx); print(ex); print('extra kids',new); print('old extra',len(viol)); 
for v in viol[:12]: print(v)
