# cross-checks: least.py and fail.py against all plays; the formulas of BasesLeast; plays with k+1 copies; ranks with at most b points put back
import sys,itertools,functools; sys.path.insert(0,'../../natural-sum/scratch')
import plays,least as L,fail
n=0
for s in itertools.combinations_with_replacement([(m,c,0) for c in range(3) for m in range(3)],2):
    for k in (0,1):
        if s[0][1]+s[1][1]>2 or (k and s[0][1]+s[1][1]>1 and s[0][0]+s[1][0]>1): continue
        H=plays.H(plays.nsum(s),k)
        if H>2500: continue
        a=min(plays.allp(s,k)); t=tuple((0,c,L.num(m)) for m,c,_ in s)
        assert L.least(t,L.num(k))[0].small()==a==fail.least2(t,L.num(k))[0].small(),(s,k); n+=1
print('least = minimum over all plays:',n,'cases')
n=0
for r in (1,2,3):
    for ms in itertools.combinations_with_replacement(range(4),r):
        for k in range(3):
            q=k;x=0
            for m in ms: q+=m; x+=2**(q+1)
            assert L.least(tuple((0,1,L.num(m)) for m in ms),L.num(k))[0]==L.num(q+x); n+=1
print('least_omega:',n,'cases')
n=0
for m in range(1,5):
    for c in (1,2):
        for k in (0,1):
            l=(m-1).bit_length(); v=L.least(((0,c,L.ZERO),)*m,L.num(k))[0]
            assert not L.alone(0,c,L.ZERO,L.num(k+l))<v+L.num(l); n+=1
print('least_copies:',n,'cases')
sys.setrecursionlimit(10**5)
@functools.lru_cache(None)
def hyd(s,k):
    if not s: return frozenset([k])
    r=set()
    for x in set(s):
        t=list(s); t.remove(x)
        if x: t+=[x-1]*(k+1)
        r|=hyd(tuple(sorted(t)),k+1)
    return frozenset(r)
def B(i,n):
    if i==0: return n+1
    k=n+1
    for _ in range(n+1): k=B(i-1,k)
    return k
for s,k in (((1,),0),((1,),1),((1,),3),((2,),0),((2,),1),((1,2),0),((1,1),1),((1,1,1),0),((0,2),0)):
    v=k
    for i in s: v=B(i,v)
    h=hyd(s,k); print('copies: ranks',s,'k =',k,'least',min(h),'greatest',max(h)); assert max(h)==v
@functools.lru_cache(None)
def rk(b,s):
    if not s: return 0
    r=0
    for x in set(s):
        t=list(s); t.remove(x)
        for j in range(b+1 if x else 1):
            for q in itertools.combinations_with_replacement(range(x),j): r=max(r,rk(b,tuple(sorted(t+list(q))))+1)
    return r
rep=lambda b,n: sum(b**i for i in range(n))
for b,s in ((1,(3,)),(2,(3,)),(3,(2,)),(2,(1,2)),(3,(1,1)),(1,(1,2))):
    assert rk(b,s)==sum(rep(b,x+1) for x in s); print('at most',b,'back, ranks',s,'rank',rk(b,s))
L.CAP=130; s=((1,0,L.num(1)),(0,9,L.num(1))); L.capped.clear()
v,o=L.least(s,L.ZERO); a=fail.least2(s,L.ZERO,first=0)[0]; b=fail.least2(s,L.ZERO,first=1)[0]
print('w^2+1, w9+1: least begins with tape',o[0],'(1 is w9+1)',v==b,b<a,'capped branches',len(L.capped))
print(' least      ',str(b)[:150]); print(' w^2 first  ',str(a)[:150])
