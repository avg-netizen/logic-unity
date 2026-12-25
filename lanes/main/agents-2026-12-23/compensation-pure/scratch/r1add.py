# r1add.py C [maxpoints] : ordinals of the structure with addition, order 1, by notations; least last values v+(Q) of patterns Q of
# order 2 for the relations T1, T2, against the order of the pure values (rank.log of ../../pattern-order/scratch, complete for <= 5 points).
# Notation: an ordinal is a tuple of principal numbers, not increasing. A principal number is ('X',i) (the number bound at depth i) or
# ('N',w,p): the least principal a > p with a <=_1 a+w, where w may contain a itself as ('X',depth).  Hand derivation in NOTE.md.
import sys,re
from functools import lru_cache
sys.setrecursionlimit(100000)
@lru_cache(300000)
def cp(a,b,d):                      # principal numbers at depth d
    if a==b: return 0
    if a[0]=='X':
        if b[0]=='X': return -1 if a[1]<b[1] else 1
        return -1 if co(b[2],(a,),d)>=0 else 1
    if b[0]=='X': return -cp(b,a,d)
    if co(a[2],(b,),d)>=0: return 1
    if co(b[2],(a,),d)>=0: return -1
    return co(a[1],b[1],d+1)
@lru_cache(300000)
def co(x,y,d):
    for a,b in zip(x,y):
        c=cp(a,b,d)
        if c: return c
    return (len(x)>len(y))-(len(x)<len(y))
def add(x,y,d):
    if not y: return x
    i=len(x)
    while i and cp(x[i-1],y[0],d)<0: i-=1
    return x[:i]+y
def low(t,k,s):                     # replace X_k by s (a term at depth k), lower the names above k
    if t[0]=='X': return s if t[1]==k else (('X',t[1]-1) if t[1]>k else t)
    return ('N',tuple(low(a,k,lift(s,k)) for a in t[1]),tuple(low(a,k,s) for a in t[2]))
def lift(s,k): return lft(s,k)
def lft(t,k):                       # raise bound names >= k by 1 (s moves one binder deeper)
    if t[0]=='X': return ('X',t[1]+1) if t[1]>=k else t
    return ('N',tuple(lft(a,k) for a in t[1]),tuple(lft(a,k) for a in t[2]))
@lru_cache(300000)
def rw(a,d):                        # w of a, with a itself put in; at depth d
    return tuple(low(t,d,a) for t in a[1]) if a[0]=='N' else None
def has(t,k): return t==('X',k) if t[0]=='X' else any(has(a,k) for a in t[1]+t[2])
def subs(w,d,k,out):                # principal parts of w (depth d) that do not contain a name >= k
    for t in w:
        if t[0]=='X': continue
        if d==k and t not in out: out.append(t)
        elif d>k and not any(has(t,j) for j in range(k,d)):
            u=t
            for j in range(d,k,-1): u=low(u,j-1,('X',99))   # only lowers the names
            if u not in out: out.append(u)
        subs(t[2],d,k,out); subs(t[1],d+1,k,out)
    return out
def close(w,d):                     # reach closes up: if X_d < b <= v, b a part of v, and b reaches beyond v, then so does X_d
    X=('X',d); n=0
    while True:
        best=w
        for s in subs(w,d+1,d+1,[]):
            if cp(s,X,d+1)>0:
                f=add((s,),rw(s,d+1),d+1)
                if co(best,f,d+1)<0: best=f
        if best==w: return w
        w=best; n+=1
        if n>30: raise Exception('loop')
def params(w,d):                    # greatest principal part of w (depth d+1) below X_d; names > d do not occur in it
    X=('X',d); m=()
    for t in subs(w,d+1,d+1,[])+[('X',i) for i in range(d) if any(has(z,i) for z in w)]:
        if cp(t,X,d+1)<0 and co((t,),m,d+1)>0: m=(t,)
    return m
def mentions(t,k): return has(t,k)
@lru_cache(300000)
def mk(w,p,d):
    w=close(w,d); q=tuple(low(z,d,('X',99)) for z in params(w,d))   # as a term at depth d
    if co(q,p,d)>0: p=q
    return ('N',w,p)
memo={}
def prin(c,d):
    k=('p',c,d)
    if k in memo: return memo[k]
    out=set()
    if c==1:
        out.add(mk((),(),d)); 
        for i in range(d): out.add(('X',i))
    else:
        for cw in range(0,c):
            for w in ords(cw,d+1):
                for p in ords(c-1-cw,d): out.add(mk(w,p,d))
    memo[k]=out; return out
def ords(c,d):
    k=('o',c,d)
    if k in memo: return memo[k]
    out=set()
    if c==0: out.add(())
    else:
        for c1 in range(1,c+1):
            for a in prin(c1,d):
                for r in ords(c-c1,d):
                    if not r or cp(a,r[0],d)>=0: out.add((a,)+r)
    memo[k]=out; return out
def sh(x,d=0):
    if not x: return '0'
    def one(a):
        if a[0]=='X': return 'abcdefgh'[a[1]]
        if a==ONE: return '1'
        return 'N('+sh(a[1],d+1)+(';'+sh(a[2],d) if a[2] else '')+')'
    return '+'.join(one(a) for a in x)
ONE=mk((),(),0)
def sub(y,x):
    for i,a in enumerate(x):
        if i>=len(y): raise ValueError
        if y[i]!=a and cp(y[i],a,0)!=0: return y[i:]
    return y[len(x):]
def main():
    C=int(sys.argv[1]); MP=int(sys.argv[2])
    from functools import cmp_to_key
    L=[]
    for c in range(1,C+1): L+=list(ords(c,0))
    L.sort(key=cmp_to_key(lambda x,y:co(x,y,0)))
    U=[]
    for x in L:
        if U and co(U[-1],x,0)==0: continue
        U.append(x)
    n=len(U); print('cost <=',C,': terms',len(L),'ordinals',n,flush=True)
    import bisect
    key=cmp_to_key(lambda x,y:co(x,y,0)); K=[key(x) for x in U]
    # T1 from i reaches an interval; T2 = T1 and larger last term
    up1=[0]*n; 
    lastrank={}
    ls=[x[-1] for x in U]
    ps=sorted(set(ls),key=cmp_to_key(lambda a,b:cp(a,b,0)))
    rk={}; r=-1; prev=None
    for a in ps:
        if prev is None or cp(prev,a,0)!=0: r+=1
        rk[a]=r; prev=a
    lr=[rk[a] for a in ls]
    for i,x in enumerate(U):
        s=x[-1]; top=add(x[:-1],add((s,),rw(s,0),0),0)   # greatest y with x T1 y
        up1[i]=bisect.bisect_right(K,key(top))-1
    pats=[]
    for l in open('../../pattern-order/scratch/rank.log'):
        m=re.match(r'rank (\d+) (.*)',l)
        if m:
            cols=[tuple(map(int,c.split(','))) for c in re.findall(r'\(([^)]*)\)',m.group(2))]
            if len(cols)<=MP: pats.append((int(m.group(1)),cols,m.group(2)))
    def rels(M):
        N=len(M); R=[[0]*N for _ in range(N)]
        par0=[-1]*N; par1=[-1]*N
        for j in range(N):
            i=j-1
            while i>=0 and M[i][0]>=M[j][0]: i-=1
            par0[j]=i
            i=par0[j]
            while i>=0 and M[i][1]>=M[j][1]: i=par0[i]
            par1[j]=i
        for j in range(N):
            i=par0[j]
            while i>=0: R[i][j]=1; i=par0[i]
            i=par1[j]
            while i>=0: R[i][j]=2; i=par1[i]
        return R
    def least(M,cap):
        # least top: search tops upward; points from the top down
        R=rels(M); N=len(M)
        from functools import lru_cache as lc
        def fits(j,x,ch):          # ch: chosen points for j+1..N-1
            for k,y in ch:
                r=R[j][k]
                if r>=1 and up1[x]<y: return False
                if r==2 and lr[x]>=lr[y]: return False
            return True
        def rec(j,ch):
            if j<0: return ch
            hi=ch[-1][1]-1 if ch else 0
            need=[y for k,y in ch if R[j][k]]
            if not need and not any(R[i][j] for i in range(j)): 
                # free point: take the greatest place
                return rec(j-1,ch+[(j,hi)]) if hi>=0 else None
            for x in range(hi,-1,-1):
                if fits(j,x,ch):
                    r=rec(j-1,ch+[(j,x)])
                    if r: return r
            return None
        for t in range(N-1,cap):
            r=rec(N-2,[(N-1,t)])
            if r: return t,r
        return None,None
    res={}
    for rank,M,name in pats:
        t,r=least(M,n)
        res.setdefault(rank,[]).append((t if t is not None else 10**9,name,r))
    ranks=sorted(res); m=[min(res[q])[0] for q in ranks]
    print('classes',len(ranks)); bad=0
    F=[None]*len(ranks); cur=10**9
    for i in range(len(ranks)-1,-1,-1):
        cur=min(cur,m[i]); F[i]=cur
    for i,q in enumerate(ranks):
        fl='' 
        if i and F[i]<=F[i-1] and F[i]<10**9: fl=' <<<< F not larger than for the class before'; bad+=1
        lo=min(res[q]); hi=max(res[q])
        s=lambda t:'none in the list' if t>=10**9 else sh(U[t])
        print(q,lo[1],s(lo[0]),('| highest: %s %s'%(hi[1],s(hi[0])) if hi[0]!=lo[0] else ''),fl)
    # is v+ monotone on single patterns?
    A=[(q,t,nm) for q in ranks for t,nm,_ in res[q] if t<10**9]
    inv=[(a,b) for a in A for b in A if a[0]<b[0] and a[1]>=b[1]]
    print('F fails at',bad,'classes; pairs of patterns e(Q)<e(P), v(Q)>=v(P):',len(inv))
    for a,b in inv[:12]: print('   ',a[2],sh(U[a[1]]),' >= ',b[2],sh(U[b[1]]))
if __name__=='__main__': main()
