import sys
P=[0]*200000
M=0
for l in open(sys.argv[1]):
    a,b=l.split();P[int(a)]=int(b);M=max(M,int(a))
from collections import Counter
for Q,q in ((4,2),(8,4),(16,4),(32,8),(64,8),(128,8),(256,8),(512,16)):
    # N=Q*c, c odd; look at c mod k
    best=[]
    for k in range(1,60):
        for r in range(k):
            v=[P[Q*c] for c in range(1,M//Q+1,2) if c%k==r and c>20]
            if len(v)<12: continue
            best.append((sum(x==q for x in v)/len(v),len(v),k,r,dict(Counter(v))))
    base=[b for b in best if b[2]==1][0]
    best.sort(key=lambda t:(-t[0],-t[1]))
    print('Q',Q,'base %.3f n=%d'%(base[0],base[1]))
    for b in best[:6]:print('   %.3f n=%d c=%d mod %d'%(b[0],b[1],b[3],b[2]),b[4])
