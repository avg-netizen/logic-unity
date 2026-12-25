# r1top.py C P [S]: for each top t = a + w + k, a = N(w), w of size <= C over a (r1add.py) the patterns of order 2 with <= P points that have a
# realization with top t in the points built from the parts of t (sums of <= S parts, successors of principal parts, small numbers).
# So v+(Q) is found from above.  Then: F(e) = min { v+(Q) : e(Q) >= e }, is it strictly increasing on the classes?
import sys,re,bisect
from functools import cmp_to_key
from r1add import *
C,MP=int(sys.argv[1]),int(sys.argv[2]); S=int(sys.argv[3]) if len(sys.argv)>3 else 3
key=cmp_to_key(lambda x,y:co(x,y,0))
def uniq(L):
    U=[]
    for x in sorted(L,key=key):
        if not U or co(U[-1],x,0): U.append(x)
    return U
W4=[w for c in range(0,C+1) for w in ords(c,1)]; W3=[w for c in range(0,4) for w in ords(c,1)]; W2=[w for c in range(0,3) for w in ords(c,1)]
def top_of(w,p=()):
    a=mk(w,p,0); return add((a,),tuple(low(z,0,a) for z in w),0)
def absb(t,b,k=0):                  # b (depth 1+k) replaced by X_0
    if t==b: return ('X',0)
    if t[0]=='X': return t
    return ('N',tuple(absb(a,lft(b,k+1),k+1) for a in t[1]),tuple(absb(a,b,k) for a in t[2]))
def make(E):                        # tops from the points E of the realizations found so far
    T=[(ONE,)*k for k in range(1,MP+1)]
    A=[]
    for e in E:                     # e with a part b of it as the new name: e = u(b)
        l=tuple(lft(z,0) for z in e); A.append(l)
        for b in clos(e,[]):
            if b!=ONE: A.append(tuple(absb(z,lft(b,0)) for z in l))
    ws=list(set(add(x,y,1) for x in W4+A for y in W2))
    base=[top_of(w) for w in ws]; T+=base
    for e in E:
        for w in W3:
            T.append(top_of(w,e)); T.append(add(e,top_of(w),0)); T.append(add(e,tuple(low(z,0,e[-1]) for z in w),0) if e[-1]!=ONE else e)
    return uniq([t+(ONE,)*k for t in T for k in range(MP-1)])
def clos(t,out,d=0):                # closed principal parts
    for a in t:
        if a[0]=='N':
            if d==0:
                if a not in out: out.append(a)
            elif not any(has(a,j) for j in range(d)):
                u=a
                for j in range(d,0,-1): u=low(u,j-1,('X',99))
                if u not in out: out.append(u)
            clos(a[2],out,d); clos(a[1],out,d+1)
    return out
one=(ONE,)
n1=mk(one,(),0); n2=mk(one+one,(),0); e0=mk((('X',0),),(),0)
small=[one*k for k in range(1,MP+1)]+[(n1,),(n1,)+one,(n1,)+one*2,(n2,),(n2,)+one,(n2,)+one*2,(e0,),(e0,n1),(e0,n1)+one]
def local(t):
    P=[a for a in clos(t,[]) if a!=ONE]
    P=P+[mk((),(a,),0) for a in P]
    P=uniq([(a,) for a in P if co((a,),t,0)<=0]); V=[()]; allv=[]
    for _ in range(S):
        W=[]
        for x in V:
            for a in P: W.append(add(x,a,0))
        V=uniq(W); allv+=V
    allv=uniq([x for x in allv if co(x,t,0)<=0])
    ext=[x+one*k for x in allv for k in (1,2)]
    return uniq([x for x in allv+ext+small if co(x,t,0)<=0]+[t])
pats=[]
for l in open('../../pattern-order/scratch/rank.log'):
    m=re.match(r'rank (\d+) (.*)',l)
    if m:
        cols=[tuple(map(int,c.split(','))) for c in re.findall(r'\(([^)]*)\)',m.group(2))]
        if len(cols)<=MP: pats.append((int(m.group(1)),cols,m.group(2)))
def rels(M):
    N=len(M); R=[[0]*N for _ in range(N)]; p0=[-1]*N; p1=[-1]*N
    for j in range(N):
        i=j-1
        while i>=0 and M[i][0]>=M[j][0]: i-=1
        p0[j]=i
        while i>=0 and M[i][1]>=M[j][1]: i=p0[i]
        p1[j]=i
        i=p0[j]
        while i>=0: R[i][j]=1; i=p0[i]
        i=p1[j]
        while i>=0: R[i][j]=2; i=p1[i]
    return R
all_=[(q,rels(M),nm,len(M)) for q,M,nm in pats]
ky=lambda R:tuple(map(tuple,R)); need={}
if len(sys.argv)>5:                 # only these patterns, and what they contain with the same last point
    want=set(); st=[R for q,R,nm,N in all_ if nm in sys.argv[5].split(';')]
    while st:
        R=st.pop(); k=ky(R)
        if k in want: continue
        want.add(k); N=len(R); st+=[[[R[i][j] for j in range(N) if j!=x] for i in range(N) if i!=x] for x in range(N-1)]
    all_=[a for a in all_ if ky(a[1]) in want]; pats=[p for p in pats if p[2] in set(a[2] for a in all_)]
for q,R,nm,N in all_:               # patterns without one point below the last: they must have a place first
    need[nm]=[ky([[R[i][j] for j in range(N) if j!=x] for i in range(N) if i!=x]) for x in range(N-1)] if N>1 else []
byN={nm:ky(R) for q,R,nm,N in all_}
E=[]; ROUNDS=int(sys.argv[4]) if len(sys.argv)>4 else 3; old=None
for rnd in range(ROUNDS):
    tops=make(E); todo=list(all_); val={}; done=set()
    from itertools import chain
    it_=iter(tops); t=None; seen=0
    while True:
        if not seen:
            t=next(it_,None)
            if t is None: break
        if not todo: break
        elig=[it for it in todo if all(k in done for k in need[it[2]])]; skip=[it for it in todo if not all(k in done for k in need[it[2]])]
        if not elig: seen=0; continue
        V=local(t); n=len(V); reach=[]
        for x in V:
            s=x[-1]; reach.append(add(x[:-1],add((s,),rw(s,0),0),0))
        KV=[key(x) for x in V]; g1=[0]*n; g2=[0]*n      # bit masks: sources of T1, T2 to j
        ls=sorted(set(x[-1] for x in V),key=cmp_to_key(lambda a,b:cp(a,b,0))); rk={}; r=-1; pv=None
        for a in ls:
            if pv is None or cp(pv,a,0): r+=1
            rk[a]=r; pv=a
        lr=[rk[x[-1]] for x in V]
        for i in range(n):
            for j in range(i+1,bisect.bisect_right(KV,key(reach[i]))):
                g1[j]|=1<<i
                if lr[i]<lr[j]: g2[j]|=1<<i
        left=[]; seen=0
        for it in elig:
            q,R,nm,N=it
            def rec(j,cand):            # cand[i]: mask of possible places for i <= j
                if j<0: return []
                c=cand[j]
                while c:
                    x=c.bit_length()-1; c^=1<<x
                    nc=[cand[i]&(g2[x] if R[i][j]==2 else g1[x] if R[i][j]==1 else (1<<x)-1) for i in range(j)]
                    if all(nc) or j==0:
                        r=rec(j-1,nc)
                        if r is not None: return r+[x]
                return None
            r=rec(N-1,[(1<<(n-1))-1]*(N-1)+[1<<(n-1)])
            if r is None: left.append(it)
            else: val[nm]=(t,[V[x] for x in r],q); done.add(byN[nm]); seen=1
        todo=left+skip
    print('tops',len(tops),'patterns',len(pats),'without a place in the list',len(todo))
    
    cur={nm:v[0] for nm,v in val.items()}
    ch=[nm for nm in cur if old is None or nm not in old or co(old[nm],cur[nm],0)]
    print('round',rnd,'changed',len(ch),flush=True); old=cur
    E=uniq([x for v in val.values() for x in v[1]])
idx={id(t):i for i,t in enumerate(tops)}
res={}
for nm,(t,r,q) in val.items(): res.setdefault(q,[]).append((idx[id(t)],nm,r))
ranks=sorted(set(q for q,_,_ in pats)); m=[min(res[q])[0] if q in res else 10**9 for q in ranks]
F=[]; cur=10**9
for x in reversed(m): cur=min(cur,x); F.append(cur)
F.reverse(); bad=0
for i,q in enumerate(ranks):
    fl=''
    if i and F[i]<=F[i-1] and F[i]<10**9: fl='  <<<< F not larger than for the class before'; bad+=1
    if q in res:
        a=min(res[q]); b=max(res[q])
        print(q,a[1],' '.join(map(sh,a[2])),('| highest: %s  %s'%(b[1],' '.join(map(sh,b[2]))) if b[0]!=a[0] else ''),fl)
    else: print(q,'none',[nm for qq,_,nm in pats if qq==q][:1],fl)
A=[(q,i,nm) for q in res for i,nm,_ in res[q]]
inv=[(a,b) for a in A for b in A if a[0]<b[0] and a[1]>=b[1]]
print('F fails at',bad,'classes; pairs with e(Q) < e(P), v(Q) >= v(P):',len(inv))
for a,b in inv[:15]: print('   ',a[2],sh(tops[a[1]]),' >= ',b[2],sh(tops[b[1]]))
