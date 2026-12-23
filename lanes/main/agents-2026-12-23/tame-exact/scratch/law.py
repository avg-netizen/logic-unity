# the law of the new comparison: for two children A, B of an unstable limit tape, one has a tape of finitely certified equal rank below the other
# certificate: M and del calls on either side, equal tapes, and both successors with certified predecessors.  So: run both chains to the first limit tape; the limit tapes must be equal and the numbers of successors too.
from rk import *
from collections import deque
import sys,random,collections,time
def norm(p,b=400,ml=120):
    """(first limit tape or base, number of successors before it)"""
    s=0
    for _ in range(b):
        c=case(p)
        if c in('zero','limit'): return (p,s)
        if len(p)>ml: return None
        s+= c=='successor'
        p=step(p,0)
    return None
def hits(A,B,cap=3000,ml=60):
    """is there W below B with norm W = norm A"""
    a=norm(A)
    if a is None: return None
    dq=deque([B]);seen={B};full=True
    while dq and len(seen)<cap:
        q=dq.popleft()
        if norm(q)==a: return True
        for j in ((0,1,2) if case(q)=='limit' else (0,)):
            r=step(q,j)
            if r is None or r in seen: continue
            if len(r)>ml: full=False;continue
            seen.add(r);dq.append(r)
        if case(q)=='limit': full=False
    return False if full and not dq else None
if __name__=='__main__':
    n=int(sys.argv[1]);T=float(sys.argv[2]);seed=int(sys.argv[3]);rng=random.Random(seed);t0=time.time();c=collections.Counter();ex={}
    def gen():
        if n<=6:
            for h in tapes(n-1):
                if not stable(h):
                    for a in range(3,n): yield h+(((0,1,2,a,n,n+1),3),)
        else:
            while True:
                h=base+tuple(rng.choice(rows(i)) for i in range(3,n))
                if not stable(h): yield h+(((0,1,2,rng.randint(3,n-1),n,n+1),3),)
    for L in gen():
        if time.time()-t0>T: c['time']+=1;break
        clear();K=[step(L,m) for m in range(3)]
        r=[rk(k,3000,150) for k in K]
        inf=any(x and any(x[:-1]) for x in r)
        kind='rank?' if None in r else ('infinite' if inf else 'finite')
        if kind=='finite': c['finite']+=1;continue
        if kind=='rank?': c['rank?']+=1;continue
        for m in ((0,1),(1,2)):
            z=hits(K[m[0]],K[m[1]])
            c[(kind,z)]+=1
            if kind=='infinite' or z is True: ex.setdefault((kind,z),[]).append((show(L),m,[sr(x) if x else None for x in r]))
    print(n,seed,dict(c))
    for k in ex:
        for e in ex[k][:(12 if k[0]=='infinite' else 4)]: print('  ',k,*e)
