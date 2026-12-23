from law3 import *
random.seed(int(__import__('sys').argv[1])); typ=collections.Counter(); ex={}; mlen=collections.Counter()
for L in (14,20,30,40):
  for t in range(60):
    P=fam(4)[:L]
    for s in range(500):
        c=case(P)
        if c=='zero':break
        r=random.random()
        if c=='limit':
            Q=step(P,random.choice((0,0,1,2))); P=Q[:random.randint(max(4,min(len(Q),L)*2//3),min(len(Q),L))] if r<.5 else Q[:L]
        else: P=step(P,0)[:L]
        if r>.93 and len(P)>6: P=P[:random.randint(5,len(P))]
        g=par(P); n=len(P); k=g[n]
        if k[0] in 'NS':
            a=k[-1]
            for i in range(a+1,n):
                p=ptk(g,i)
                if p<a:
                    q=a;w=''
                    while q!=p and q>2:
                        w+=g[q][0]; q=g[q][-1] if g[q][0] in 'NSFK' else 0
                    key=(k[0],w,g[i][0]); typ[key]+=1; ex.setdefault(key,kind(P))
for k,v in typ.most_common(): print(k,v,ex[k][:300])
