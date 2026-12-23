import random,sys,time
from collections import Counter
from model import *
from laws import roots
def last(r): return fe(r[0],3)
def check(X):
    n=len(X); r=X[-1]; k=kind(r); s=r[0]; out=[]
    if k in 'BR': return out
    kd=[None]+[kind(q) for q in X]; p=[0]+[last(q) for q in X]
    if '?' in kd[n]: return ['kind FAIL '+str((len(s),r[1]))]
    def ch(i):
        o={i}
        while i>0: i=p[i]; o.add(i)
        return o
    sc=lambda i:{'K':1,'F':2,'S':2,'V':3}[kd[i]]
    SC=lambda i:X[i-1][0][sc(i)]
    # linkage
    if k=='K' and not(p[s[1]]==s[0] and kd[s[1]] in 'NFS'): out.append('k1 FAIL')
    if k in 'FSV' and not(kd[s[2]]=='K' and p[s[2]]==s[1] and kd[s[1]] in 'NS' and p[s[1]]==s[0]): out.append('k2 FAIL')
    if k=='S':
        c=s[3]
        while p[c]>s[2]: c=p[c]
        if not(p[c]==s[2] and kd[c]=='F'): out.append(f'T FAIL {kd[s[3]]}')
    if k=='V' and not(kd[s[3]]=='F' and p[s[3]]==s[2] and s[4]==n-1 and X[n-2]==(s[:4]+(n-1,n),3)): out.append('k4 FAIL')
    if k=='N' and kd[p[n]]=='V': out.append('NV FAIL')
    # U
    for i in range(p[n]+1,n):
        if kd[i] in 'KFSV' and p[n] not in ch(i): out.append(f'U FAIL {k}{kd[i]}')
    # anchor
    if k!='N': b=SC(n)
    else: a=p[n]; b= a if kd[a]=='K' else SC(a) if kd[a] in 'FS' else None
    if b:
        for i in range(b+1,n):
            if kd[i] in 'RB' or b not in ch(i): out.append(f'Anchor FAIL {k}{kd[p[n]]} {kd[i]}')
    if k=='K' and kd[p[n]]=='F':
        for i in range(p[n]+1,n):
            if p[i]==p[n]: out.append("C FAIL "+kd[i])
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
