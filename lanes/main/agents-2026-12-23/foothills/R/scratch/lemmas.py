"""Checks of the lemmas in NOTE.md, section 36, for the rule f of simple.py: 1 monotone comb, 3 contents, 4 last child, 5 proper prefixes, 6 both halves on all levels."""
import sys, random
import simple as F, anylabels as A, labels as L
f=F.f; c={k:0 for k in 'mono L3 good H PP O1 O2 combmono U'.split()}; cnt=dict(c); ex={}
def t(k,ok,x):
    cnt[k]+=1
    if not ok: c[k]+=1; ex.setdefault(k,x)
LV=(0,1,2,3,4,100,101)
def nxt(j,X): return min(l for l in A.occ(X) if l>=j)+1
rowsv=set()
for lb,S in (((0,1,2,3),5),((0,2,100,101),5),((0,1,3,100),5),((1,2,4),6)):
  for s in range(1,S):
    for X in A.allr(s,lb):
      k,Z=X[-1]
      for j in LV:
        a=f(j,X); rowsv.add((j,a))
        t('good',L.normal(a) and all(g<a for g in L.G(j,a)),(j,X))
        for q in LV:
            if q>=j:
                b=f(q,X); t('mono',b<=a,(j,q,X)); t('L3',all(g<=a for g in L.G(j,b)),(j,q,X))
        if j<=k:
            q=nxt(j,X); e=(q,f(q,X)) if q<k else (k,f(k,Z)); t('H',all(x>=e for x in a),(j,X))
      C,T,lam=L.path(X)
      if lam:
        for i in (0,1,2,3,100):
          if i<lam:
            n=0
            while n<len(C) and C[n][1]>i: n+=1
            D=L.plug(C[:n],T+((lam,()),)); Y=L.plug(C[:n],T)
            for N in range(4):
                for a in range(n+1):
                    W=L.plug(C[:a],T+((lam,()),)); W1=L.plug(C[:a],T+((i,Y),))
                    for l in LV:
                        if l>i: t('O1',f(l,W1)<f(l,W),(l,i,W,Y))
                        else: t('O2',f(l,W1)<f(l,D),(l,i,W,Y))
                        w=f(l,W)
                        t('PP',all(w[:p]<f(l,W1) for p in range(len(w))),(l,i,W,Y))
                Y=L.plug(C[:n],T+((i,Y),))
R=[a for _,a in rowsv]; random.seed(1)
for _ in range(400000):
    V,V2=sorted(random.sample(R,2)); m,m2=sorted(random.choices(R,k=2)); e,e2=sorted([(random.choice(LV),random.choice(R)) for _ in 'ab'])
    t('combmono',A.comb(V,m,e)<=A.comb(V2,m2,e2),(V,V2,m,m2,e,e2))
    if V2 and all(x>e for x in V2): t('U',A.add(V,e)<V2,(V,V2,e))
print(cnt); print(c); [print(k,x) for k,x in ex.items()]
