import sys
P={}
for l in open(sys.argv[1]):
    a,b=l.split();P[int(a)]=int(b)
M=max(P)
# affine recurrences n->a n+b, and polynomials; longest tails all equal to one period, value measured vs chance
from collections import Counter
C=Counter(v for k,v in P.items() if k>1000);T=sum(C.values());pr={v:C[v]/T for v in C}
import math
res=[]
def run(name,seq):
    seq=[n for n in seq if 5<=n<=M]
    if len(seq)<4:return
    v=[P[n] for n in seq]
    j=len(v)-1
    while j>0 and v[j-1]==v[-1]: j-=1
    L=len(v)-j
    sc=-L*math.log(pr.get(v[-1],1e-6))
    res.append((sc,L,v[-1],name,seq[-1]))
cnt=0
for a in range(2,10):
  for b in range(-40,41):
    for s in range(1,60):
      n=s;seq=[]
      while n<=M and n>0 and len(seq)<40:
        seq.append(n);nn=a*n+b
        if nn<=n:break
        n=nn
      cnt+=1;run((a,b,s),seq)
for a in range(1,13):
  for b in range(-12,13):
    for c in range(-20,21):
      cnt+=1;run(('quad/2',a,b,c),[ (a*k*k+b*k)//2+c for k in range(200,520) if (a*k*k+b*k)%2==0 and 5<=(a*k*k+b*k)//2+c<=M])
for m in range(2,400):
  for r in range(m):
    cnt+=1;run(('mod',m,r),list(range(M-(M-r)%m-m*60,M+1,m)))
res.sort(key=lambda x:-x[0])
print(cnt,'families; ln(count)=%.1f'%math.log(cnt))
for r in res[:14]:print('%.1f'%r[0],r[1:])
