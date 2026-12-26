"""Families P_n (one <=_1-chain of points a with leaves of kinds 1..K) in which the reach of the leaves changes along the sequence.
P_n is made of n rounds, for i=0..n-1: go down to a level, push some points a, then set leaves; the levels, numbers and reaches
are functions of i and n. A leaf with reach v is above the lowest v points of the current branch.
Asks for each family: is some P_m covered by P_n, m<n<=TOP?  Usage: deficits.py SEED COUNT KINDS TOP"""
import random,sys,time
def fn(rng):
    k=rng.choice(['c','i','n-i','i/2','(n-i)/2','n/2','n','min','alt','sq'])
    c=rng.randint(0,2); s=rng.choice([0,0,1])
    def f(i,n):
        v={'c':c,'i':i,'n-i':n-i,'i/2':i//2,'(n-i)/2':(n-i)//2,'n/2':n//2,'n':n,'min':min(i,n-i),'alt':(i%2)*i,'sq':(i*i)%(n+1)}[k]
        return v+s
    return f,(k,c,s)
def family(rng,K):
    # down: keep v lowest or drop v highest; number of pushes 1..3 or a function; leaves: list of (kind, from below / from above, function)
    down=(rng.choice('ba'),)+fn(rng); push=fn(rng) if rng.random()<.4 else (lambda i,n,c=rng.randint(1,2):c,'const')
    lv=[(rng.randint(1,K),rng.choice('ba'))+fn(rng) for _ in range(rng.randint(1,K+1))]
    inner=rng.random()<.3
    def P(n):
        out=[];st=[]
        def leaves(i):
            for k,d,f,_ in lv:
                v=f(i,n); out.append((k,frozenset(st[:v] if d=='b' else st[:max(0,len(st)-v)])))
        for i in range(n):
            v=down[1](i,n); st[:]=st[:v] if down[0]=='b' else st[:max(0,len(st)-v)]
            for _ in range(max(1,min(push[0](i,n),4))):
                out.append((0,frozenset(st))); st.append(len(out)-1)
                if inner: leaves(i)
            if not inner: leaves(i)
        return out
    return P,(down[0],down[2],push[1],[(k,d,g) for k,d,_,g in lv],inner)
class Out(Exception): pass
def covers(P,Q,limit=30000):
    n,m=len(P),len(Q)
    if n>m: return False
    last=[max([j for j in range(n) if i in P[j][1]],default=-1) for i in range(n)]
    dead=set(); cnt=0; f=[0]*n
    def go(i,lo):
        nonlocal cnt
        if i==n: return True
        key=(i,lo,tuple(f[k] for k in range(i) if last[k]>=i))
        if key in dead: return False
        cnt+=1
        if cnt>limit: raise Out
        need={f[a] for a in P[i][1]}
        for y in range(lo,m-(n-i)+1):
            if P[i][0]==Q[y][0] and need<=Q[y][1]:
                f[i]=y
                if go(i+1,y+1): return True
        dead.add(key); return False
    return go(0,0)
if __name__=='__main__':
    sys.setrecursionlimit(10000)
    rng=random.Random(int(sys.argv[1])); N,K,top=map(int,sys.argv[2:5]); t0=time.time(); hist={}; none=[]; und=0
    for _ in range(N):
        P,d=family(rng,K); Ps=[P(n) for n in range(1,top+1)]; res=None; un=False
        for b in range(1,top):
            for a in range(b):
                try:
                    if covers(Ps[a],Ps[b]): res=(a+1,b+1); break
                except Out: un=True
            if res: break
        if res: hist[res[1]]=hist.get(res[1],0)+1
        elif un: und+=1
        else: none.append(d)
    print('kinds',K,'families',N,'first covering at n =',dict(sorted(hist.items())),'undecided',und,'none',len(none),'s',round(time.time()-t0,1))
    for d in none[:8]: print('  NONE',d)
