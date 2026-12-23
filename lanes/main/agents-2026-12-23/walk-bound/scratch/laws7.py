import random,sys,time
from collections import Counter
from model import *
from laws import roots
def last(r): return fe(r[0],3)
def check(X):
    n=len(X); r=X[-1]; k=kind(r); s=r[0]; out=[]
    if k in 'BR': return out
    if k=='?': return ['kind FAIL']
    kd=[None]+[kind(q) for q in X]; p=[0]+[last(q) for q in X]
    def spine(q):
        o=[]
        while True:
            o.append(q)
            if kd[q]=='K': return o,'K'
            if kd[q]=='F': return o+[p[q]],'K'
            if kd[q] in 'SN': q=p[q]; continue
            return o,kd[q]
    def below(b,strict,tag):
        for i in range(b+1,n):
            if p[i]<b or (strict and p[i]==b): out.append(f'{tag} FAIL {kd[i]}')
    def nref(a,tag):
        if kd[a] in 'VB': out.append(tag+' to V/B')
        if kd[a]=='K' and kd[p[a]]=='F': out.append(tag+' K crit F FAIL')
        if kd[a]=='S' and a+1<n and kd[a+1]=='V': out.append(tag+' S then V FAIL')
        sp,e=spine(a)
        for i in range(a+1,n):
            if p[i]<a and p[i] not in sp: out.append(f'{tag} spine {e} : row {kd[i]} to {kd[p[i]]}')
        out.append(f'info {tag} ref {kd[a]} spine end {e}')
    if k=='K':
        a,b=s[:2]
        if not(p[b]==a and kd[b] in 'NFS'): out.append('k1 FAIL')
        below(b,False,'K')
        if kd[b]=='F' and n!=b+1: out.append('KF adj FAIL')
        if b+1<n and kd[b+1]=='V': out.append('K V FAIL')
        return out
    if k=='N': nref(s[3],'N'); return out
    x,y,t=s[:3]
    if not(kd[t]=='K' and p[t]==y and kd[y] in 'NS' and p[y]==x): out.append('k2 FAIL')
    if k!='V': below(t,False,k)
    if k=='S':
        c=s[3]
        if kd[c] not in 'KFS': out.append('S.z kind FAIL')
        while p[c]>t: c=p[c]
        if not(p[c]==t and kd[c]=='F'): out.append('T FAIL')
        nref(s[3],'S')
    if k=='V':
        z=s[3]; below(z,False,'V')
        if not(kd[z]=='F' and p[z]==t and s[4]==n-1 and X[n-2]==(s[:4]+(n-1,n),3)): out.append('k4 FAIL')
    return out
def show(P): return ' '.join(kind(r)+str(list(r[0][:-2])) for r in P)
def run(L,secs,seed):
    rnd=random.Random(seed); C=Counter(); ex={}; seen=set(); t0=time.time(); kinds=Counter()
    while time.time()-t0<secs:
        P=roots[rnd.randrange(5)]; P=P[:rnd.randrange(6,min(len(P),L)+1)]
        cut=rnd.choice([.2,.35,.5]); lim=rnd.choice([1,2,4,8])
        for _ in range(rnd.choice([40,150,400])):
            if rnd.random()<cut and len(P)>6: Q=P[:rnd.randrange(max(5,len(P)-lim),len(P))]
            else: Q=step(P,rnd.choice([0,0,1,2]))
            if Q is None: Q=P[:-1] if len(P)>6 else None
            if Q is None: continue
            P=Q[:L]
            for j in range(5,len(P)+1):
                pre=P[:j]; h=hash(pre)
                if h in seen: continue
                seen.add(h); kinds[kind(pre[-1])]+=1
                for w in set(check(pre)):
                    C[w]+=1
                    if w not in ex or len(ex[w])>j: ex[w]=pre
    print(L,seed,len(seen),dict(kinds))
    for w,c in sorted(C.items()): print('  ',c,w,show(ex[w]))
if __name__=='__main__':
    for a in sys.argv[1:]:
        L,s=map(int,a.split(',')); run(L,30,s)
