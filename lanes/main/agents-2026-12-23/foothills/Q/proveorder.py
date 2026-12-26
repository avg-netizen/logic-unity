#!/usr/bin/env python3
"""proveorder.py automatic/SYSTEM.py [--seconds 60] [--bound 4200]
Steps given by a finite automaton. Learns an automaton for "rank x <= rank y" from a table of guessed ranks and then checks
exactly: total, transitive, steps go down, nothing is left out (order_iff), no infinite descent. All five: PROVED. See HOWTO.md, section 7."""
import sys,time,argparse,importlib.util,itertools,collections
import numpy as np
sys.setrecursionlimit(100000)

# ------------------------------------------------ automata. Letters 0..s-1 on each track, 0 = padding. All languages are
# closed under adding or taking away padding on all tracks at the end.
class D:
    def __init__(s,T,acc): s.T=np.array(T,dtype=np.int32); s.acc=np.array(acc,dtype=bool)
    def __len__(s): return len(s.T)
    def run(s,w,q=0):
        for a in w: q=s.T[q,a]
        return int(q)
    def has(s,w): return bool(s.acc[s.run(w)])
def minimize(A):
    seen=[0]; pos={0:0}
    for q in seen:
        for r in set(A.T[q].tolist()):
            if r not in pos: pos[r]=len(seen); seen.append(r)
    T=np.array([[pos[r] for r in row] for row in A.T[seen].tolist()],dtype=np.int32); acc=A.acc[seen]
    c=acc.astype(np.int64); n=len(set(c.tolist()))
    while 1:
        _,c2=np.unique(np.column_stack([c,c[T]]),axis=0,return_inverse=True); c2=c2.reshape(-1); m=c2.max()+1
        if m==n: break
        c,n=c2,m
    c=c2; order=[c[0]]; num={int(c[0]):0}; rep={}
    for i,k in enumerate(c.tolist()): rep.setdefault(k,i)
    for k in order:
        for r in c[T[rep[int(k)]]].tolist():
            if r not in num: num[r]=len(order); order.append(r)
    return D([[num[r] for r in c[T[rep[int(k)]]].tolist()] for k in order],[acc[rep[int(k)]] for k in order])
def build(start,step,accept,k):
    """automaton from functions, by exploring"""
    L=[start]; pos={start:0}; T=[]
    for q in L:
        row=[]
        for a in range(k):
            r=step(q,a)
            if r not in pos: pos[r]=len(L); L.append(r)
            row.append(pos[r])
        T.append(row)
        if len(L)>200000: raise MemoryError('automaton too large')
    return minimize(D(T,[accept(q) for q in L]))
def combine(A,B,op): 
    k=A.T.shape[1]; TA,TB=A.T.tolist(),B.T.tolist()
    return build((0,0),lambda q,a:(TA[q[0]][a],TB[q[1]][a]),lambda q:op(bool(A.acc[q[0]]),bool(B.acc[q[1]])),k)
AND=lambda a,b:a and b
def neg(A): return D(A.T,~A.acc)
def lift(A,s,k,tr):
    """a language on len(tr) tracks as one on k tracks"""
    idx=[]
    for w in itertools.product(range(s),repeat=k):
        v=0
        for t in tr: v=v*s+w[t]
        idx.append(v)
    return D(A.T[:,idx],A.acc)
def project_last(A,s,k):
    """there is a word on the last track"""
    n=len(A); base=s**(k-1); T=A.T.reshape(n,base,s)
    acc=A.acc.copy()                    # the hidden word may be longer
    while 1:
        new=acc|acc[T[:,0,:]].any(axis=1)
        if (new==acc).all(): break
        acc=new
    S=[[frozenset(T[q,a].tolist()) for a in range(base)] for q in range(n)]
    return build(frozenset([0]),lambda Q,a:frozenset().union(*(S[q][a] for q in Q)),lambda Q:any(acc[q] for q in Q),base)
def witness(L,s,k):
    """shortest word on k tracks accepted by all of L (automata on k tracks), or None"""
    Ts=[A.T.tolist() for A in L]; acc=[A.acc.tolist() for A in L]; st=tuple(0 for _ in L); prev={st:None}; Q=collections.deque([st])
    dead=[]                              # states from which nothing is accepted
    for A in L:
        live=A.acc.copy()
        while 1:
            new=live|live[A.T].any(axis=1)
            if (new==live).all(): break
            live=new
        dead.append(live.tolist())
    while Q:
        q=Q.popleft()
        if all(a[i] for a,i in zip(acc,q)):
            w=[]
            while prev[q]: q,a=prev[q]; w.append(a)
            w=w[::-1]; return [[(a//s**(k-1-t))%s for a in w] for t in range(k)]
        rows=[T[i] for T,i in zip(Ts,q)]
        for a,r in enumerate(zip(*rows)):
            if r not in prev and all(l[i] for l,i in zip(dead,r)): prev[r]=(q,a); Q.append(r)
        if len(prev)>3000000: raise MemoryError('check too large')
    return None

# ------------------------------------------------ steps given by linear formulas on natural numbers (binary, lowest digit first)
class Lin:
    def __init__(s,c,k): s.c=tuple(c); s.k=k
    def _o(s,o): return o if isinstance(o,Lin) else Lin((0,)*len(s.c),o)
    def __add__(s,o): o=s._o(o); return Lin([a+b for a,b in zip(s.c,o.c)],s.k+o.k)
    __radd__=__add__
    def __neg__(s): return Lin([-a for a in s.c],-s.k)
    def __sub__(s,o): return s+(-s._o(o))
    def __rsub__(s,o): return s._o(o)-s
    def __mul__(s,n): return Lin([a*n for a in s.c],s.k*n)
    __rmul__=__mul__
    def _atom(s,eq):
        n=len(s.c); c=s.c               # sum c x <= v, or = v
        def step(v,a):
            if v is None: return None
            t=v-sum(ci for i,ci in enumerate(c) if a>>(n-1-i)&1)
            if eq: return t//2 if t%2==0 else None
            return t//2
        return Fm(build(-s.k,step,lambda v:v is not None and (v==0 if eq else v>=0),2**n),('eq' if eq else 'le',c,-s.k))
    def __le__(s,o): return (s-o)._atom(False)
    def __lt__(s,o): return (s-o+1)._atom(False)
    def __ge__(s,o): return s._o(o)<=s
    def __gt__(s,o): return s._o(o)<s
    def __eq__(s,o): return (s-o)._atom(True)
    def __ne__(s,o): return ~(s==o)
    __hash__=None
class Fm:
    def __init__(s,A,e): s.A=A; s.e=e
    def __and__(s,o): return Fm(combine(s.A,o.A,AND),('and',s.e,o.e))
    def __or__(s,o): return Fm(combine(s.A,o.A,lambda a,b:a or b),('or',s.e,o.e))
    def __invert__(s): return Fm(neg(s.A),('not',s.e))
def mod(x,m,r):
    """x = r modulo m, for a sum x of variables with natural coefficients"""
    n=len(x.c)
    def step(q,a): v,p=q; return (v+p*sum(ci for i,ci in enumerate(x.c) if a>>(n-1-i)&1))%m,p*2%m
    return Fm(build((x.k%m,1),step,lambda q:q[0]==r%m,2**n),('md',tuple(x.c),m,r-x.k))

# ------------------------------------------------ steps given by rules at the end of a word: h v -> h v', v in A, v' in B, h in H
def parse(r):
    """regular expressions with letters 0-9, | * + ? ( ) into derivatives"""
    i=0
    def alt():
        nonlocal i
        t=[cat()]
        while i<len(r) and r[i]=='|': i+=1; t.append(cat())
        return ('|',frozenset(t)) if len(t)>1 else t[0]
    def cat():
        nonlocal i
        t=('e',)
        while i<len(r) and r[i] not in '|)': t=seq(t,rep())
        return t
    def rep():
        nonlocal i
        if r[i]=='(': i+=1; t=alt(); i+=1
        else: t=('l',int(r[i])); i+=1
        while i<len(r) and r[i] in '*+?':
            t=('*',t) if r[i]=='*' else seq(t,('*',t)) if r[i]=='+' else ('|',frozenset([t,('e',)])); i+=1
        return t
    return alt()
def seq(a,b):
    if a==('0',) or b==('0',): return ('0',)
    if a==('e',): return b
    if b==('e',): return a
    return ('.',a,b)
def null(t): return t[0] in 'e*' or t[0]=='|' and any(map(null,t[1])) or t[0]=='.' and null(t[1]) and null(t[2])
def der(t,a):
    k=t[0]
    if k in 'e0': return ('0',)
    if k=='l': return ('e',) if t[1]==a else ('0',)
    if k=='*': return seq(der(t[1],a),t)
    if k=='.':
        u=seq(der(t[1],a),t[2]); return union(u,der(t[2],a)) if null(t[1]) else u
    out=('0',)
    for x in t[1]: out=union(out,der(x,a))
    return out
def union(a,b):
    S=set()
    for x in (a,b): S|=set(x[1]) if x[0]=='|' else {x}
    S.discard(('0',))
    return ('0',) if not S else next(iter(S)) if len(S)==1 else ('|',frozenset(S))
def regex(r,q):
    """words over 0..q-1 as letters 1..q, then padding"""
    t=parse(r)
    def step(x,a):
        if x=='end': return x if a==0 else None
        if x is None: return None
        if a==0: return 'end' if null(x) else None
        d=der(x,a-1); return None if d==('0',) else d
    return build(t,step,lambda x:x=='end' or x is not None and null(x),q+1)
def rules(R,q):
    s=q+1; N=[]
    for r in R:
        H,A,B=r if len(r)==3 else ('('+'|'.join(map(str,range(q)))+')*',)+tuple(r)
        N.append([regex(z,q) for z in (H,A,B)])
    def step(Q,c):
        a,b=divmod(c,s); out=set()
        for (i,ph,u,v) in Q:
            H,A,B=N[i]
            if ph==0 and a==b and a>0: out|=close(i,int(H.T[u,a]))
            if ph==1: out.add((i,1,int(A.T[u,a]),int(B.T[v,b])))
        return frozenset(out)
    def close(i,u): return {(i,0,u,0)}|({(i,1,0,0)} if N[i][0].acc[u] else set())
    start=frozenset().union(*(close(i,0) for i in range(len(N))))
    return build(start,step,lambda Q:any(ph==1 and N[i][1].acc[u] and N[i][2].acc[v] for i,ph,u,v in Q),s*s)

# ------------------------------------------------ the system
class System:
    def __init__(S,M):
        S.M=M; S.o=None
        if hasattr(M,'VARS'):
            n=M.VARS; S.s=2**n; S.n=n; x=[Lin([int(i==j) for j in range(2*n)],0) for i in range(2*n)]
            f=M.step(*x); S.R=f.A; S.e=f.e; S.o=M.order(*x) if getattr(M,'order',None) else None; S.V=D([[0]*S.s],[1])
            if hasattr(M,'elements'):
                e=[Lin([int(i==j) for j in range(n)],0) for i in range(n)]; S.V=M.elements(*e).A
        else:
            q=M.LETTERS; S.s=q+1; S.n=0; S.R=rules(M.RULES,q); S.V=regex(getattr(M,'WORDS','('+'|'.join(map(str,range(q)))+')*'),q)
        for t in (0,1): S.R=combine(S.R,lift(S.V,S.s,2,[t]),AND)
    def show(S,w):
        w=list(w)
        if S.n: 
            v=[sum((a>>(S.n-1-i)&1)<<j for j,a in enumerate(w)) for i in range(S.n)]; return '('+','.join(map(str,v))+')' if S.n>1 else str(v[0])
        return ''.join(str(a-1) for a in w if a) or 'empty'
    def size(S,w): return len(w) if not S.n else sum(bin(a).count('1')<<j for j,a in enumerate(w))
    def words(S,L):
        """elements of length <= L without padding at the end"""
        out=[()] if S.V.acc[0] else []; layer=[((),0)]
        for _ in range(L):
            layer=[(w+(a,),int(S.V.T[q,a])) for w,q in layer for a in range(S.s)]
            out+=[w for w,q in layer if w[-1] and S.V.acc[q]]
            if S.n==0: layer=[(w,q) for w,q in layer if w[-1]]
        return out

# ------------------------------------------------ the table: ranks below w^6 guessed from the steps
K=6
class Table:
    def __init__(T,S,L):
        T.S=S; T.L=L; s=S.s; R=S.R; n=len(R); T.rank={}
        # tails: states reached when x is over
        ok=R.acc.copy()
        while 1:
            new=ok|ok[R.T[:,:s]].any(axis=1)
            if (new==ok).all(): break
            ok=new
        T.live=ok; reach=np.zeros((n,n),bool); G=np.zeros((n,n),bool); P=np.zeros((n,n),bool)
        for q in range(n):
            if ok[q]:
                for b in range(s):
                    r=R.T[q,b]
                    if ok[r]:
                        G[q,r]=True
                        if b: P[q,r]=True
        C=G|np.eye(n,dtype=bool)
        for _ in range(n.bit_length()+1): C=(C.astype(int)@C.astype(int))>0
        cyc=np.array([any(P[p,r] and C[r,p] for p in range(n) for r in range(n) if C[q,p]) for q in range(n)]) # a cycle with a letter
        T.infinite=cyc
        can=[R.acc.copy()]                 # can[i]: accepted with at most i more letters on y
        for _ in range(L+1): can.append(can[-1]|can[-1][R.T[:,:s]].any(axis=1))
        T.can=can; T.Rl=R.T.tolist(); T.W=S.words(L); T.set=set(T.W); T.busy=set()
        for x in T.W: T.get(x)
    def succ(T,x):
        """successors of length <= L, and whether these are all; None if infinitely many"""
        s=T.S.s; L=T.L; layer=[((),0,0)]       # the third entry: state at the end of x
        for i in range(L):
            a=x[i] if i<len(x) else 0; nl=[]
            for w,q,g in layer:
                row=T.Rl[q]
                for b in range(s):
                    r=row[a*s+b]
                    if (T.can[L-i-1][r] if i+1>=len(x) else T.live2[r]): nl.append((w+(b,),r,r if i<len(x) else g))
            layer=nl
        out={}; full=True; inf=False
        for w,q,g in layer:
            if T.S.R.acc[q]:
                w=list(w)
                while w and w[-1]==0: w.pop()
                out[tuple(w)]=g if T.infinite[g] else None
        q0={0}
        for a in x: q0={r for q in q0 for r in T.Rl[q][a*s:a*s+s] if T.live2[r]}
        inf=any(T.infinite[q] for q in q0)
        if not inf:                        # are there longer ones?
            Q={0}
            for i in range(L): Q={r for q in Q for r in T.Rl[q][(x[i] if i<len(x) else 0)*s:][:s] if T.live2[r]}
            full=True; seen=set(); st=[r for q in Q for b in range(1,s) for r in [T.Rl[q][b]] if T.live[r]]; full=not st
            if full:                       # letters after some padding
                Z=set(Q)
                for _ in range(len(T.Rl)):
                    Z={T.Rl[q][0] for q in Z}
                    if any(T.live[T.Rl[q][b]] for q in Z for b in range(1,s)): full=False; break
        return out,full,inf
    def sup(T,F):
        """least bound of an infinite family, guessed from the greatest ranks up to size k, for growing k (size: length of a word, sum of numbers)"""
        q=[]
        for k in sorted({l for l,_ in F}):
            G=[g for l,g in F if l<=k]
            if None in G: break
            q.append(max(G))
        if len(q)<2: return None
        a,b=q[-2:]
        if a==b: return plus(b) if len(q)>2 and q[-3]==b else None
        i=next(i for i in range(K) if a[i]!=b[i])
        return b[:i-1]+(b[i-1]+1,)+(0,)*(K-i) if i else None
    @property
    def live2(T):
        if not hasattr(T,'_l2'):
            ok=T.S.R.acc.copy()
            while 1:
                new=ok|ok[T.S.R.T].any(axis=1)
                if (new==ok).all(): break
                ok=new
            T._l2=ok.tolist()
        return T._l2
    def get(T,x):
        if x in T.rank: return T.rank[x]
        if x in T.busy: raise Loop(x)
        T.busy.add(x); Y,full,inf=T.succ(x); r=None
        # families: successors whose state at the end of x allows arbitrarily long y; the others are single ones
        core=[]; fam=collections.defaultdict(list)
        for y,g in Y.items():
            v=T.get(y)
            if g is None: core.append(v)
            else: fam[g].append((T.S.size(y),v))
        T.busy.discard(x)
        if (inf or full) and None not in core:
            f=[T.sup(F) for F in fam.values()]
            if None in f: f=[T.sup([z for F in fam.values() for z in F])]   # too few members in one family: all together
            c=[plus(v) for v in core]+f
            if inf and not fam: c=[None]
            r=None if None in c else max(c,default=(0,)*K)
        T.rank[x]=r; return r
class Loop(Exception): pass
def plus(r): return r[:-1]+(r[-1]+1,)
def showrank(r):
    p=[]
    for i,c in enumerate(r):
        e=K-1-i
        if c: p.append(str(c) if e==0 else 'w'+(f'^{e}' if e>1 else '')+(f'.{c}' if c>1 else ''))
    return '+'.join(p) or '0'

# ------------------------------------------------ learning (observation table; unknown entries match everything)
class Learner:
    def __init__(L,T): L.E=[()]; L.set(T)
    def set(L,T): L.T=T; L.s=T.S.s; L.memo={}
    def label(L,w):
        r=L.memo.get(w,0)
        if r==0:
            s=L.s; x=[a//s for a in w]; y=[a%s for a in w]
            for z in (x,y):
                while z and z[-1]==0: z.pop()
            x,y=tuple(x),tuple(y); g=L.T.rank.get(x,'?'); h=L.T.rank.get(y,'?')
            if g=='?' or h=='?': r=False if len(x)<=L.T.L and len(y)<=L.T.L and (x not in L.T.set or y not in L.T.set) else None
            else: r=None if g is None or h is None else g<=h
            L.memo[w]=r
        return r
    def hypothesis(L,cap=150):
        acc=[()]; rows=[tuple(L.label(e) for e in L.E)]; T=[]
        def fits(r,t): return all(a is None or b is None or a==b for a,b in zip(r,t))
        for q in acc:
            row=[]
            for a in range(L.s**2):
                w=q+(a,); r=tuple(L.label(w+e) for e in L.E); j=next((j for j,t in enumerate(rows) if t==r),None)
                if j is None:              # unknown entries: the state that agrees on most known ones
                    m=[(sum(a is not None and a==b for a,b in zip(r,t)),-j) for j,t in enumerate(rows) if fits(r,t)]
                    if m: j=-max(m)[1]
                if j is None: j=len(acc); acc.append(w); rows.append(r)
                row.append(j)
            T.append(row)
            if len(acc)>cap: return None
        L.acc=acc; return D(T,[r[0] is True for r in rows])
    def widen(L,ws):
        """a failed exact check outside the known part of the table: look at more continuations"""
        n0=len(L.E)
        for x,y in itertools.permutations(ws,2):
            w=tuple(a*L.s+b for a,b in itertools.zip_longest(x,y,fillvalue=0))
            for i in range(len(w),-1,-1):
                if len(w)-i<L.T.L and w[i:] not in L.E and len(L.E)<60: L.E.append(w[i:])
        return len(L.E)>n0
    def learn(L,w,H):
        """w is known and H is wrong on it"""
        want=L.label(w); q=0; new=[]
        for i in range(len(w)+1):
            if L.label(L.acc[H.run(w[:i])]+w[i:]) not in (want,None): new=[w[i:]]; break
        for e in new+[w[i:] for i in range(len(w),-1,-1)]:
            if e not in L.E: L.E.append(e); return True
        return False
def mismatch(L,H):
    """first pair of the table on which H is wrong"""
    T=L.T; s=L.s; W=[x for x in T.W if T.rank[x] is not None]; n=T.L
    if not hasattr(T,'arr'):
        T.arr=np.array([list(x)+[0]*(n-len(x)) for x in W],dtype=np.int32).reshape(len(W),n); T.rk=np.array([T.rank[x] for x in W])
        u={r:i for i,r in enumerate(sorted(set(map(tuple,T.rk.tolist()))))}; T.num=np.array([u[tuple(r)] for r in T.rk.tolist()])
    for i in range(0,len(W),64):
        q=np.zeros((min(64,len(W)-i),len(W)),dtype=np.int32)
        for t in range(n): q=H.T[q,T.arr[i:i+64,t][:,None]*s+T.arr[:,t][None,:]]
        bad=H.acc[q]!=(T.num[i:i+64][:,None]<=T.num[None,:])
        if bad.any():
            a,b=np.argwhere(bad)[0]; x,y=T.arr[i+a],T.arr[b]; w=(x*s+y).tolist()
            while w and w[-1]==0: w.pop()
            return tuple(w)
    return None

# ------------------------------------------------ the exact checks
def descent(S,H):
    """is there an infinite sequence of elements, each one strictly above the next? Follow the limit of the sequence letter by letter:
    p: both on the limit; o: old element (over) against the limit element now read; c: this element against the limit."""
    N=neg(H); s=S.s; T=N.T.tolist(); V=S.V.T.tolist(); st=(0,None,0,0,0); L=[st]; pos={st:0}; edges=[]
    for (p,o,c,v,w) in L:
        i=pos[(p,o,c,v,w)]; out=[]
        for u in range(s):
            for a in range(s):               # u: letter of the limit, a: letter of this element
                out.append(((T[p][u*s+u],None if o is None else T[o][a],T[c][a*s+u],V[v][a],V[w][u]),0))
        if (o is None or N.acc[o]) and S.V.acc[v]: out.append(((p,c,p,w,w),1))   # this element ends, the next one begins
        for r,b in out:
            if r not in pos: pos[r]=len(L); L.append(r)
            edges.append((i,pos[r],b))
        if len(L)>400000: raise MemoryError('descent check too large')
    from scipy.sparse import csr_matrix
    from scipy.sparse.csgraph import connected_components
    E=np.array(edges); _,comp=connected_components(csr_matrix((np.ones(len(E)),(E[:,0],E[:,1])),shape=(len(L),)*2),directed=True,connection='strong')
    # a boundary inside a component; two boundaries without a letter between them would repeat one element, which is not strictly above itself
    return any(b and comp[i]==comp[j] and i!=j for i,j,b in edges),len(L)
def exact(S,H,values=False):
    """None if all conditions hold, otherwise the name of the failing one and elements"""
    s=S.s; V=S.V; v2=[lift(V,s,2,[t]) for t in (0,1)]; v3=[lift(V,s,3,[t]) for t in (0,1,2)]; N=neg(H)
    w=None if values else witness([lift(N,s,2,[0,1]),lift(N,s,2,[1,0])]+v2,s,2)
    if w: return 'not total',w
    w=witness([S.R,H],s,2)
    if w: return 'a step x -> y does not go down',w
    low=combine(lift(S.R,s,3,[1,2]),lift(H,s,3,[0,2]),AND)      # tracks z, x, y: x -> y and z <= y
    ex=project_last(low,s,3)
    w=witness([neg(ex),lift(N,s,2,[1,0])]+v2,s,2)
    if w: return 'z is below x, but no step of x is at or above z (z, x)',w
    if values: return None                                 # H compares values in a well-order
    w=witness([lift(H,s,3,[0,1]),lift(H,s,3,[1,2]),lift(N,s,3,[0,2])]+v3,s,3)
    if w: return 'not transitive',w
    bad,n=descent(S,H)
    if bad: return 'infinite descent',[]
    return None

def main():
    ap=argparse.ArgumentParser(); ap.add_argument('system'); ap.add_argument('--seconds',type=float,default=120); ap.add_argument('--bound',type=int,default=70000,help='largest number of elements in the table; it grows until this or the time is reached'); ap.add_argument('--show',action='store_true'); ap.add_argument('--lean',metavar='FILE.lean',help='write a proof for Lean (numbers only)'); a=ap.parse_args()
    sp=importlib.util.spec_from_file_location('system',a.system); M=importlib.util.module_from_spec(sp); sys.modules.setdefault('proveorder',sys.modules['__main__']); sp.loader.exec_module(M)
    t0=time.time(); S=System(M); say=lambda *x:print(*x,flush=True)
    say(f'{a.system}: automaton of the steps has {len(S.R)} states, {S.s} letters')
    if S.o is not None:                                    # a candidate of the user is checked first
        H=S.o.A
        for t in (0,1): H=combine(H,lift(S.V,S.s,2,[t]),AND)
        H=minimize(H)
        vals=getattr(M.order,'values',False)
        try: r=exact(S,H,vals)
        except MemoryError as e: r=(f'a check becomes too large ({e})',[])
        if r is None:
            say(f'  PROVED from the given formula. "rank x <= rank y" is read by an automaton with {len(H)} states. Checked exactly: '+('' if vals else 'total, transitive, no infinite descent, ')+'every step goes down, nothing left out.'+(' (An order given by values is total, transitive and without infinite descent.)' if vals else ''))
            if a.lean:
                import leancert; say(leancert.write(a.lean,S,H,a.system))
            say(f'  {time.time()-t0:.0f} s'); return H
        say('  the given formula is not the order of the ranks: '+r[0]+' '+', '.join(S.show(w) for w in r[1]))
    n=2; 
    while len(S.words(n+1))<=min(a.bound,300) and n<9: n+=1
    L=None; rounds=0
    while 1:
        try: T=Table(S,n)
        except Loop as l: say(f'  A run comes back to {S.show(l.args[0])}: not all runs end.'); return
        known=sum(r is not None for r in T.rank.values())
        say(f'  table: {len(T.W)} elements of length <= {n}, {known} ranks guessed, e.g. '+', '.join(f'{S.show(x)}: {showrank(T.rank[x])}' for x in T.W[-1:0:-max(1,len(T.W)//5)] if T.rank[x] is not None))
        if known<3:
            if len(S.words(n+1))<=a.bound: n+=1; continue
            say('  NOTHING LEARNED: too few ranks could be guessed'); return
        if L is None: L=Learner(T)
        else: L.set(T)
        why=''
        while 1:
            if time.time()-t0>a.seconds: say(f'  TIME IS UP{", last: "+why if why else ""}'); return
            H=L.hypothesis()
            if H is None: why='more than 150 states'; break
            w=mismatch(L,H); rounds+=1
            if w is not None:
                if not L.learn(w,H): why='table not explained'; break
                continue
            H=minimize(H)
            try: r=exact(S,H)
            except MemoryError as e: why=f'a check becomes too large ({e})'; break
            if r is None:
                say(f'  PROVED. "rank x <= rank y" is read by an automaton with {len(H)} states ({rounds} rounds). Checked exactly: total, transitive,\n  every step goes down, nothing left out, no infinite descent. So all runs end, and this is the order of the ranks.')
                if a.show: say('  accepting:',np.nonzero(H.acc)[0].tolist(),'\n  table (letter of x times',S.s,'+ letter of y):\n',H.T)
                if a.lean:
                    import leancert; say(leancert.write(a.lean,S,H,a.system))
                say(f'  {time.time()-t0:.0f} s'); return H
            why=f'{r[0]}: '+', '.join(S.show(w) for w in r[1])
            if not L.widen(r[1]): break
        say(f'  not yet: {why}')
        if len(S.words(n+1))>a.bound: say(f'  NOT PROVED. Either the order of the ranks is not read by any automaton, or the table (--bound {a.bound}) is too small, or a guess is wrong.\n  {time.time()-t0:.0f} s'); return
        n+=1
if __name__=='__main__': main()
