#!/usr/bin/env python3
"""findmaps.py SYSTEM.py [--seconds 60] [--size N] [--phi]
Looks for maps that take the elements of a terminating system apart inside the system, with a rank formula.
See HOWTO.md. The system is given by its steps only."""
import sys, time, importlib.util, itertools, random, argparse, collections
from functools import lru_cache, cmp_to_key
sys.setrecursionlimit(100000)

# ---------------------------------------------------------------- ordinals
class Cnf:
    """below eps0: tuple of exponents, non-increasing; comparison of tuples is the order"""
    zero=(); one=((),)
    lt=staticmethod(lambda a,b:a<b)
    @staticmethod
    def add(a,b): return tuple(x for x in a if x>=b[0])+b if b else a
    @staticmethod
    def w(e): return (e,)
    @staticmethod
    def nat(a,b): return tuple(sorted(a+b,reverse=True))
    @staticmethod
    def pred(a): return a[:-1] if a and a[-1]==() else None
    @staticmethod
    @lru_cache(200000)
    def fs(a,j):
        g,e=a[:-1],a[-1]
        return g+(e[:-1],)*j if e[-1]==() else g+(Cnf.fs(e,j),)
    @staticmethod
    def show(a):
        if a==(): return '0'
        r=[]
        for e,g in itertools.groupby(a):
            n=len(list(g))
            if e==(): r.append(str(n)); continue
            s=Cnf.show(e); s='w' if s=='1' else 'w^'+(s if len(s)==1 else '('+s+')')
            r.append(s+('.'+str(n) if n>1 else ''))
        return '+'.join(r)
class Phi:
    """below Gamma0: tuple of blocks (i,a) = phi_i(a) with a < phi_i(a), non-increasing"""
    zero=(); one=(((),()),)
    @staticmethod
    @lru_cache(None)
    def cb(x,y):
        (i,a),(j,b)=x,y; c=Phi.cmp(i,j)
        return Phi.cmp(a,b) if c==0 else Phi.cmp(a,(y,)) if c<0 else Phi.cmp((x,),b)
    @staticmethod
    def cmp(a,b):
        for x,y in zip(a,b):
            if x!=y: return Phi.cb(x,y)
        return (len(a)>len(b))-(len(a)<len(b))
    @staticmethod
    def lt(a,b): return a!=b and Phi.cmp(a,b)<0
    @staticmethod
    def add(a,b): return tuple(x for x in a if x==b[0] or Phi.cb(x,b[0])>=0)+b if b else a
    @staticmethod
    def phi(i,a): return a if len(a)==1 and Phi.lt(i,a[0][0]) else ((i,a),)
    @staticmethod
    def w(e): return Phi.phi((),e)
    @staticmethod
    def nat(a,b): return tuple(sorted(a+b,key=cmp_to_key(Phi.cb),reverse=True))
    @staticmethod
    def pred(a): return a[:-1] if a and a[-1]==((),()) else None
    @staticmethod
    def fin(n): return Phi.one*n
    @staticmethod
    def m1(a): return a[1:] if a and a[0]==((),()) else a       # -1+a
    @staticmethod
    def above(k,t):
        """the argument g with phi_k(g) the greatest value of phi_k that is <= t; None if there is none"""
        if not t: return None
        i,a=t[0]; c=Phi.cmp(k,i)
        if c==0: return a
        if c<0: return (t[0],)                  # a fixed point of phi_k
        return Phi.above(k,a)                   # index too small: look inside the argument
    @staticmethod
    @lru_cache(200000)
    def fs(t,j):
        g,(i,a)=t[:-1],t[-1]; p=Phi.pred(a)
        if i==():
            if p is not None: return g+(((),p),)*j if len(p)!=1 or not Phi.lt((),p[0][0]) else g+p*j
            return Phi.add(g,Phi.phi((),Phi.fs(a,j)))
        if a==() or p is not None:
            s=() if a==() else Phi.add(Phi.phi(i,p),Phi.one)
            q=Phi.pred(i)
            if q is None: return Phi.add(g,Phi.phi(Phi.fs(i,j),s))
            for _ in range(j): s=Phi.phi(q,s)
            return Phi.add(g,s)
        return Phi.add(g,Phi.phi(i,Phi.fs(a,j)))
    @staticmethod
    def show(t):
        if t==(): return '0'
        r=[]
        for (i,a),g in itertools.groupby(t):
            n=len(list(g))
            if i==(): 
                if a==(): r.append(str(n)); continue
                s=Phi.show(a); s='w' if s=='1' else 'w^'+(s if len(s)==1 else '('+s+')')
            else: s='phi_'+Phi.show(i)+'('+Phi.show(a)+')'
            r.append(s+('.'+str(n) if n>1 else ''))
        return '+'.join(r)

# ---------------------------------------------------------------- pieces
class No(Exception): pass
def word_maps():
    """pivots, rests, parts and labels for words over the natural numbers. Pivot -1: there is none."""
    def last(P): return lambda x: next((i for i in range(len(x)-1,-1,-1) if P(x,x[i])),-1)
    def first(P): return lambda x: next((i for i in range(len(x)) if P(x,x[i])),-1)
    piv={'last 0':last(lambda x,a:a==0),'last least letter':last(lambda x,a:a==min(x)),'last letter':lambda x:len(x)-1,
      'last letter below the last one':last(lambda x,a:a<x[-1]),'last letter equal to the first':last(lambda x,a:a==x[0]),
      'first 0':first(lambda x,a:a==0),'first least letter':first(lambda x,a:a==min(x)),'first letter':lambda x:0,
      'first greatest letter':first(lambda x,a:a==max(x)),'last greatest letter':last(lambda x,a:a==max(x))}
    rest={'before':lambda x,p:x[:p] if p>=0 else (),'up to':lambda x,p:x[:p+1],'after':lambda x,p:x[p+1:],'from':lambda x,p:x[max(p,0):],
      'all but':lambda x,p:x[:p]+x[p+1:] if p>=0 else x}
    def low(d):
        def f(x,p,y):
            k=d(x,p,y)
            if any(a<k for a in y): raise No
            return tuple(a-k for a in y)
        return f
    chg={'':lambda x,p,y:y,'lowered by 1':low(lambda x,p,y:1),'lowered by its least letter':low(lambda x,p,y:min(y,default=0)),
      'lowered by the pivot':low(lambda x,p,y:x[p] if p>=0 else 0),'lowered by the pivot+1':low(lambda x,p,y:x[p]+1 if p>=0 else 0),
      'without its last letter':lambda x,p,y:y[:-1],'without its first letter':lambda x,p,y:y[1:]}
    B=[('nothing',lambda x:())]+[(f'the word {r} the {q}',lambda x,f=f,g=g:g(x,f(x))) for q,f in piv.items() for r,g in rest.items()]
    C=B+[(f'the word {r} the {q}, {c}',lambda x,f=f,g=g,h=h:h(x,f(x),g(x,f(x)))) for c,h in chg.items() if c for q,f in piv.items() for r,g in rest.items()]
    def lab(f,d=0):
        def g(x):
            p=f(x)
            return x[p+d] if p>=0 and p+d<len(x) else 0
        return g
    K=[(q,lab(f)) for q,f in piv.items()]+[('letter after the '+q,lab(f,1)) for q,f in piv.items()]+[('last letter minus the '+q,lambda x,f=f:x[-1]-x[f(x)] if f(x)>=0 else x[-1]) for q,f in piv.items()]+[('length',len),('number of letters 0',lambda x:x.count(0))]
    return B,C,K
def tree_maps():
    """ordered trees: tuple of the subtrees at the root"""
    def size(t): return 1+sum(map(size,t))
    def leaf(t): return t==()
    piv={'last':lambda t:len(t)-1,'first':lambda t:0 if t else -1,'smallest':lambda t:min(range(len(t)),key=lambda i:size(t[i]),default=-1),
      'largest':lambda t:max(range(len(t)),key=lambda i:size(t[i]),default=-1)}
    rest={'the tree without the':lambda t,p:t[:p]+t[p+1:] if p>=0 else (),'what stands before the':lambda t,p:t[:max(p,0)],'what stands after the':lambda t,p:t[p+1:]}
    sub={'the':lambda s:s,'without its last subtree, the':lambda s:s[:-1],'without its first subtree, the':lambda s:s[1:],'the last subtree of the':lambda s:s[-1] if s else (),'the first subtree of the':lambda s:s[0] if s else ()}
    B=[('nothing',lambda t:())]+[(f'{r} {q} subtree',lambda t,f=f,g=g:g(t,f(t))) for q,f in piv.items() for r,g in rest.items()]
    C=B+[(f'{r} {q} subtree',lambda t,f=f,g=g:g(t[f(t)]) if t else ()) for q,f in piv.items() for r,g in sub.items()]
    def high(t): return 1+max(map(high,t)) if t else 0
    K=[('number of subtrees',len),('number of points',lambda t:size(t)-1),('height',high)]
    for q,f in piv.items():
        K+=[(f'number of points of the {q} subtree',lambda t,f=f:size(t[f(t)]) if t else 0),(f'number of points of the {q} subtree above its lowest',lambda t,f=f:size(t[f(t)])-1 if t else 0),
          (f'number of subtrees of the {q} subtree',lambda t,f=f:len(t[f(t)]) if t else 0),(f'height of the {q} subtree',lambda t,f=f:high(t[f(t)]) if t else 0)]
    return B,C,K
def number_maps():
    """pairs (B,N): the number N, to be read in base B"""
    def digs(x):
        B,N=x; r=[]
        while N: N,d=divmod(N,B); r.append(d)
        return r
    def lo(x):
        d=digs(x); return next((i for i in range(len(d)) if d[i]),0)
    def hi(x): return max(len(digs(x))-1,0)
    e={'lowest':lo,'highest':hi}
    B=[('nothing',lambda x:(x[0],0)),('the half, rounded down',lambda x:(x[0],x[1]//2)),('one less',lambda x:(x[0],max(x[1]-1,0))),('the number divided by the base',lambda x:(x[0],x[1]//x[0]))]
    for q,f in e.items():
        B+=[(f'the number less its {q} power',lambda x,f=f:(x[0],x[1]-x[0]**f(x) if x[1] else 0)),(f'the number without its {q} digit',lambda x,f=f:(x[0],x[1]-digs(x)[f(x)]*x[0]**f(x) if x[1] else 0))]
    C=B+[(f'the {q} exponent',lambda x,f=f:(x[0],f(x))) for q,f in e.items()]+[(f'the {q} digit',lambda x,f=f:(x[0],digs(x)[f(x)] if x[1] else 0)) for q,f in e.items()]
    K=[(f'the {q} exponent',f) for q,f in e.items()]+[(f'the {q} digit',lambda x,f=f:digs(x)[f(x)] if x[1] else 0) for q,f in e.items()]+[('number of digits',lambda x:len(digs(x)))]
    return B,C,K
MAPS={'word':word_maps,'tree':tree_maps,'number':number_maps}

# ---------------------------------------------------------------- formulas: p value of the rest, s of the part, k the label
def forms(phi):
    if not phi:
        A=Cnf
        return A,[('P + w^S',False,lambda p,s,k:A.add(p,A.w(s))),('P (+) w^S  (natural sum)',False,lambda p,s,k:A.nat(p,A.w(s))),
          ('w^S + P',False,lambda p,s,k:A.add(A.w(s),p)),('P + S',False,lambda p,s,k:A.add(p,s)),
          ('P + w^k',True,lambda p,s,k:A.add(p,A.w(A.one*k))),('P (+) w^k  (natural sum)',True,lambda p,s,k:A.nat(p,A.w(A.one*k)))]
    A=Phi
    def nxt(p,s,k):
        if k==0: return A.add(p,A.w(s))
        g=A.above(A.fin(k),p); e=A.w(s)
        return A.phi(A.fin(k),A.m1(e) if g is None else A.add(g,e))
    return A,[('P + phi_k(S)',True,lambda p,s,k:A.add(p,A.phi(A.fin(k),s))),
      ('P + w^S if k = 0, P + phi_k(-1+S) if k > 0',True,lambda p,s,k:A.add(p,A.w(s) if k==0 else A.phi(A.fin(k),A.m1(s)))),
      ('P + w^S if k = 0; phi_k(g + w^S) if k > 0, phi_k(g) the greatest value of phi_k up to P (no such g: phi_k(-1+w^S))',True,nxt)]

# ---------------------------------------------------------------- the test
class Fail(Exception):
    def __init__(s,why,x=None): s.why=why; s.x=x
class Big(Exception):
    """a limit of the program was reached; says nothing about the proposal"""
class Table:
    def __init__(s,S,size,limit,copies):
        s.S=S; s.kind=S.KIND; s.copies=copies; s.el=[]; s.memo={}; s.size=0; s.of={}
        for n in range(1,size+1):
            new=[x for x in S.elements(n)]
            if len(s.el)+len(new)>limit and n>1: break
            for x in new: s.of[x]=n
            s.el+=new; s.size=n
        s.lim=[x for x in s.el if s.case(x)[0]=='lim']
        s.runs=[]
    def descend(s,rng,number=300,steps=12,start=None):
        """elements met on runs from the table: a table with a bound on letters is not closed under steps"""
        seen=set(s.lim); L=start or s.lim; t=time.time()
        for i in range(number):
            if time.time()-t>6: break
            x=L[i%len(L)] if i<len(L) else rng.choice(L)
            for _ in range(steps):
                C=s.calls(x,rng.choice((1,1,2,3)))
                if not C: break
                x=rng.choice(C)
                if len(str(x))>400: break
                if x not in seen and s.case(x)[0]=='lim': seen.add(x); s.runs.append(x)
        s.runs.sort(key=lambda x:len(str(x)))
    def calls(s,x,n):
        k=(x,n); r=s.memo.get(k)
        if r is None: r=s.memo[k]=tuple(dict.fromkeys(s.S.calls(x,n)))
        return r
    def case(s,x):
        """('zero',), ('fin',calls) if the calls do not depend on n, or ('lim',)"""
        k=('case',x); r=s.memo.get(k)
        if r is None:
            C=[set(s.calls(x,n)) for n in range(4)]
            r=('zero',) if not any(C) else ('fin',tuple(C[0])) if C[0]==C[1]==C[2]==C[3] else ('lim',)
            s.memo[k]=r
        return r
def value(T,A,b,c,k,G):
    """the value that a proposal gives; steps are used at 0 and where the calls do not depend on n"""
    memo={}; busy=set(); inside=getattr(T.S,'inside',lambda x:True)
    def v(x):
        r=memo.get(x)
        if r is not None: return r
        if x in busy: raise Fail('taking apart does not end',x)
        if len(busy)>400: raise Big
        busy.add(x)
        z=T.case(x) if inside(x) else ('zero',) if x in ((),) else ('lim',)
        if z[0]=='zero': r=A.zero
        elif z[0]=='fin':
            r=A.zero
            for y in z[1]:
                u=A.add(v(y),A.one)
                if A.lt(r,u): r=u
        else:
            try: P,S,q=b(x),c(x),k(x) if k else 0
            except (No,IndexError,ValueError): raise Fail('a map is not defined',x)
            if P==x or S==x: raise Fail('taking apart does not end',x)
            if q<0: raise Fail('a map is not defined',x)
            r=G(v(P),v(S),q)
        busy.discard(x); memo[x]=r
        if len(r)>3000: raise Big
        return r
    v.memo=memo; v.busy=busy
    return v
def test(T,A,v,xs,J=3,secs=None):
    """1: steps lower v. 2: the calls come arbitrarily near (first J terms of the usual sequence).
    Returns the number of elements that could be decided. secs: stop after this time."""
    done=0; t=time.time()
    for x in xs:
        if secs and time.time()-t>secs: break
        try: one(T,A,v,x,J); done+=1
        except (Big,RecursionError): v.busy.clear()
    if xs and not done: raise Fail('nothing could be decided (limits of the program)',xs[0])
    return done
def one(T,A,v,x,J):
    if 1:
        z=T.case(x); r=v(x)
        if z[0]!='lim': return
        if r==A.zero: raise Fail('a step does not lower the value',x)
        p=A.pred(r); goal=[p] if p is not None else [A.fs(r,j) for j in range(1,J+1)]
        got=0; n=0
        top=T.copies+T.of.get(x,8)
        while n<3 or (got<len(goal) and n<=top):
            for y in T.calls(x,n):
                u=v(y)
                if not A.lt(u,r): raise Fail('a step does not lower the value',x)
                while got<len(goal) and not A.lt(u,goal[got]): got+=1
            n+=1
        if got<len(goal): raise Fail('the steps stay too low',x)
def merge(maps,xs):
    """maps with the same results on the table are taken together, the first name is kept"""
    d={}
    for name,f in maps:
        r=[]
        for x in xs:
            try: r.append(f(x))
            except (No,IndexError,ValueError): r.append(None)
        d.setdefault(tuple(r),[]).append((name,f))
    return [(L[0][0],L[0][1],[n for n,_ in L[1:]]) for k,L in d.items()]

def structure(T,A,b,c,v,G):
    """conditions of log_rank / nat_rank that can be read off, on the table"""
    for x in T.lim:
        u=b(x); e=v(c(x)); w=v(u)
        for n in range(3):
            for y in T.calls(x,n):
                m=0
                while y!=u and A.lt(w,v(y)) and m<500:
                    if T.case(y)[0]=='lim': 
                        if not A.lt(v(c(y)),e): return False
                        y=b(y)
                    else:
                        z=T.case(y)
                        if z[0]!='fin' or len(z[1])!=1: return False
                        y=z[1][0]
                    m+=1
                if y!=u and v(y)!=w: return False
    return True

def said(f):
    try: return 'yes, on the table' if f() else 'no'
    except (Big,RecursionError): return 'not decided'

def machines(q,states):
    """small automata for words over 0..q-1: read from one end, at each letter write it or not, go to a state or stop.
    S = what was written, P = what was not read, with or without the letter at the stop"""
    acts=[(w,t) for w in (0,1) for t in range(states)]+[(0,-1)]
    def run(tab,right):
        def f(x):
            st=0; out=[]; i=len(x)-1 if right else 0
            while 0<=i<len(x):
                w,t=tab[st*q+x[i]]
                if t<0: break
                if w: out.append(x[i])
                st=t; i+=-1 if right else 1
            if right: return tuple(reversed(out)),x[:i+1],x[:max(i,0)]
            return tuple(out),x[i:],x[i+1:]
        return f
    for tab in itertools.product(acts,repeat=q*states):
        for right in (True,False):
            f=run(tab,right)
            for keep in (1,2):
                yield tab,right,keep,(lambda x,f=f,k=keep:f(x)[k]),(lambda x,f=f:f(x)[0])
def search_machines(T,states,deadline,log):
    A,F=forms(False); F=[g for g in F if not g[1]]
    q=1+max(a for x in T.el for a in x); small=T.lim[:25]; found=[]; why=collections.Counter(); dead=[]; tried=0; cut=False; seen=set()
    log(f'  automata with {states} states and a stop over {q} letters: {2*(2*states+1)**(q*states)} (two directions)')
    for tab,right,keep,b,c in machines(q,states):
        if tried%64==0 and time.time()>deadline: cut=True; break
        key=tuple((b(x),c(x)) for x in small)
        if key in seen: 
            key=tuple((b(x),c(x)) for x in T.lim[:200])
            if key in seen: continue
        seen.add(key); seen.add(tuple((b(x),c(x)) for x in T.lim[:200]))
        for name,_,G in F:
            tried+=1; v=value(T,A,b,c,None,G)
            try:
                test(T,A,v,small); test(T,A,v,T.lim); nr=test(T,A,v,T.runs,2,1.5)
                d='; '.join(f'state {i//q}, letter {i%q}: '+('stop' if t<0 else ('write' if w else 'drop')+f', to {t}') for i,(w,t) in enumerate(tab))
                found.append((name,'what is left unread'+(' without the letter at the stop' if keep==2 else ''),f'what the automaton writes, read from the {"right" if right else "left"} [{d}]','',0,0,v,b,c,None,G,[],[],[],nr))
            except Fail as f: why[f.why]+=1; dead.append((T.of.get(f.x,99) if f.x in T.of or f.x in T.runs else 0,f.why,name,'unread',str(tab),'',f.x))
    return A,found,dead,why,tried,cut

def search(T,phi,deadline,log):
    A,F=forms(phi)
    if hasattr(T.S,'maps'): B,C,K=T.S.maps()
    else: B,C,K=MAPS[T.kind]()
    xs=T.lim[:400] if T.kind!='number' else T.lim[:200]
    # results of maps are compared on the limits only: elsewhere the steps decide
    # the parts of the first elements count too: two maps may agree on the table and differ on a part outside it
    ys=dict.fromkeys(xs)
    for x in xs[:60]:
        for _,f in B+C:
            try: ys.setdefault(f(x))
            except (No,IndexError,ValueError): pass
    ins=getattr(T.S,'inside',lambda x:True); xset=set(xs)
    ys=[y for y in ys if y!=() and (y in xset or not ins(y) or T.case(y)[0]=='lim')]
    B=merge(B,ys); C=merge(C,ys); K=merge(K,ys)
    log(f'  {"phi" if phi else "powers of w"}: {len(B)} rests, {len(C)} parts, {len(K)} labels that differ on the table')
    small=T.lim[:25]; found=[]; dead=[]; why=collections.Counter(); tried=0; cut=False
    jobs=[]
    for name,lab,G in F:
        for kn,k,ka in (K if lab else [('',None,[])]):
            Cs=C if 'S' in name else [('-',(lambda x:() if T.kind!='number' else (x[0],0)),[])]
            jobs.append((name,G,kn,k,ka,Cs))
    for name,G,kn,k,ka,Cs in jobs:
        for bn,b,ba in B:
            for cn,c,ca in Cs:
                if tried%64==0 and time.time()>deadline: cut=True; break
                tried+=1
                v=value(T,A,b,c,k,G)
                try:
                    test(T,A,v,small); test(T,A,v,T.lim); nr=test(T,A,v,T.runs,2,1.5)
                    found.append((name,bn,cn,kn,len(ba),len(ca),v,b,c,k,G,ba,ca,ka,nr))
                except Fail as f:
                    why[f.why]+=1; dead.append((T.of.get(f.x,99) if f.x in T.of or f.x in T.runs else 0,f.why,name,bn,cn,kn,f.x))
            if cut: break
        if cut: break
    return A,found,dead,why,tried,cut

def main():
    ap=argparse.ArgumentParser(); ap.add_argument('system'); ap.add_argument('--seconds',type=float,default=60); ap.add_argument('--size',type=int,default=0)
    ap.add_argument('--phi',action='store_true',help='only formulas with phi'); ap.add_argument('--automata',type=int,default=0,help='number of states: search small automata in place of the list'); ap.add_argument('--limit',type=int,default=700); ap.add_argument('--runs',type=int,default=400); ap.add_argument('--copies',type=int,default=4)
    a=ap.parse_args(); t0=time.time()
    sp=importlib.util.spec_from_file_location('system',a.system); S=importlib.util.module_from_spec(sp); sp.loader.exec_module(S)
    T=Table(S,a.size or 50,a.limit,a.copies); T.descend(random.Random(2),a.runs)
    say=lambda *x:print(*x,flush=True)
    say(f'{a.system}: {len(T.el)} elements up to size {T.size}, {len(T.lim)} with calls that depend on n; {len(T.runs)} more met on runs')
    show=getattr(S,'show',str); done=False
    for phi in ([True] if a.phi else [False] if a.automata else [False,True]):
        left=a.seconds-(time.time()-t0)
        dl=time.time()+(left*0.45 if not phi and not a.phi and not a.automata else left)*0.9
        A,found,dead,why,tried,cut=search_machines(T,a.automata,dl,say) if a.automata else search(T,phi,dl,say)
        say(f'  {tried} proposals tried{" (TIME IS UP, list not finished)" if cut else ""}; rejected: '+', '.join(f'{k} {n}' for k,n in why.most_common()))
        if dead:
            m=max(d[0] for d in dead); h=collections.Counter(d[0] for d in dead)
            say('  size at which wrong proposals fail (runs = only on elements met on runs):',', '.join(f'{"runs" if n==99 else n}: {m_}' for n,m_ in sorted(h.items()) if n))
            for d in [d for d in dead if d[0]==m][:2]: say(f'    late failure, size {d[0] if d[0]<99 else "(runs)"}: {d[2]}, P = {d[3]}, S = {d[4]}{", k = "+d[5] if d[5] else ""}: {d[1]} at {show(d[6])}')
        if found:
            done=True
            # larger elements
            big=[]
            if hasattr(S,'sample'):
                rng=random.Random(1); big=[x for x in (S.sample(rng) for _ in range(300)) if T.case(x)[0]=='lim']
            vals={}; keep=[]
            for f in found:
                res='passes'
                try: res=f'passes ({f[14]} elements on runs, {test(T,A,f[6],big,2,2)} larger ones)'
                except Fail as e: res=f'FAILS on a larger element: {e.why} at {show(e.x)}'
                keep.append((res,f))
                if res[0]=='p': vals.setdefault(tuple(f[6](x) for x in T.lim),[]).append(f)
            say(f'  FOUND {len(found)} proposals that pass on the table; {len(big)} larger elements tried; {len(vals)} different rank function(s)')
            keep.sort(key=lambda r:(r[0][0]!='p',len(r[1][1])+len(r[1][2])+len(r[1][3])))
            for res,f in keep[:6]:
                name,bn,cn,kn,na,nc,v,b,c,k,G,ba,ca,ka,nr=f
                say(f'    rank = {name}\n      P: {bn}'+(f'\n      S: {cn}' if 'S' in name else '')+(f'\n      k: {kn}' if kn else '')+f'\n      {res}'+(f'; the same on the table: {na} other rests, {nc} other parts' if na+nc else ''))
                if name=='P + w^S' and res[0]=='p': say('      each call is the rest followed by smaller blocks (condition 1 of log_rank): '+said(lambda:structure(T,A,b,c,v,G)))
            if vals:
                v=next(iter(vals.values()))[0][6]
                say('    values: '+'; '.join(f'{show(x)} -> {A.show(v(x))}' for x in T.lim[:8]))
                break
            done=False
    if not done: say('  NOTHING FOUND. This says only that the maps are not in the list; see HOWTO.md.')
    if not done and T.kind in ('tree','word') and not a.automata:
        import findvalues
        findvalues.sign(T,show); say(f'  Try: python3 findvalues.py {a.system} --values 2 (or 3)')
    say(f'  {time.time()-t0:.0f} s')
if __name__=='__main__': main()
