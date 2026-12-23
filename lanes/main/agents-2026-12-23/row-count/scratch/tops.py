from mem import *
import random
def pairs(m):  # K4 F5 K6 F5 K8 ... level 1 with m pairs
    s='B B R N3 K4'.split(); n=5
    for i in range(m): s+=['F5','K%d'%(n+1)]; n+=2
    return ' '.join(s)
for m in (1,2,3,4):
    s=pairs(m); print(m,s,kids(mk(s)))
def ext(s,pick):
    k=kids(mk(s)); return s+' '+pick(k)
for m in (2,3,4):
    s=pairs(m); s=s.rsplit(' ',1)[0]   # ends with F5
    hist=[]
    # build new level: S t z(last), K, F..., greedy largest K/F
    for r in range(30):
        k=kids(mk(s)); 
        F=[x for x in k if x[0]=='F']; Kk=[x for x in k if x[0]=='K']; last=s.split()[-1]; n=len(s.split())
        hist.append((last,k[-6:]))
        if not k:break
        if last[0]=='S': c='K%d'%n if 'K%d'%n in k else None
        elif last[0]=='K': c=max(F,key=lambda x:int(x[1:])) if F else None
        elif last[0]=='F':
            c='K%d'%n if 'K%d'%n in k and kids(mk(s+' K%d'%n)) else k[-1] if k[-1][0]=='S' else [x for x in k if x[0]=='S'][-1]
        if not c:break
        s+=' '+c
    print(m,len(s.split()),s); print(hist[-1])
