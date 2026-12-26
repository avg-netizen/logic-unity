"""Ordinal grammars with blocks as letters: the type of the language from the names of the blocks.
Usage: blocks.py SEED SECONDS.
Ordinals: Cantor normal form ((exponent,coefficient),...), exponents falling. Words are Polish terms, so all languages are prefix-free.
Checks: (1) replace each block by a real grammar of that type; the program without blocks must give the same;
(2) for a recursive nonterminal add up what leaves the path s^w before place M, by the union algorithm, and compare with the formula."""
import random,sys,time
from functools import cmp_to_key,lru_cache
sys.setrecursionlimit(100000)
ONE=(((),1),);W=((ONE,1),);TWO=(((),2),)
def cmp(a,b):
    for (e,c),(f,d) in zip(a,b):
        k=cmp(e,f)
        if k:return k
        if c!=d:return -1 if c<d else 1
    return (len(a)>len(b))-(len(a)<len(b))
def add(a,b):
    if not b:return a
    e,c=b[0];o=[]
    for f,d in a:
        k=cmp(f,e)
        if k>0:o.append((f,d))
        else:
            if k==0:c+=d
            break
    return tuple(o)+((e,c),)+b[1:]
def mul(a,b):
    if not a or not b:return ()
    r=()
    for f,d in b:
        r=add(r,((add(a[0][0],f),d),) if f else ((a[0][0],a[0][1]*d),)+a[1:])
    return r
def powom(a):
    if a==ONE:return a
    if not a[0][0]:return W
    return ((mul(a[0][0],W),1),)
def mx(l):return max(l,key=cmp_to_key(cmp))
def prim(a):return len(a)==1 and a[0][1]==1
def show(a):
    if not a:return '0'
    return '+'.join(('' if not e and 0 else ('w^('+show(e)+')' if e else '1'))+('' if c==1 else '*%d'%c) for e,c in a)
class G:
    """N[name]=(spine or None, productions). Forms: tuples of letters (int) and names (str). tau[letter] for blocks."""
    def __init__(S,N,tau):S.N,S.tau,S.t,S.u=N,tau,{},{}
    def T(S,b):return S.tau.get(b,ONE)
    def form(S,f):
        r=ONE
        for x in reversed(f):r=mul(r,S.T(x) if isinstance(x,int) else S.typ(x))
        return r
    def follows(S,f,s):return f[0]==s and len(f)>1 and S.follows(f[1:],s) if isinstance(f[0],int) else (S.N[f[0]][0]==s if S.N[f[0]][0] is not None else any(S.follows(p+f[1:],s) for p in S.N[f[0]][1]))
    def typ(S,X):
        if X in S.t:return S.t[X]
        s,P=S.N[X]
        if s is None:r=S.union(frozenset(P))
        else:
            al=[p[2:] for p in P if p[0]==s and len(p)>1 and p[1]==X];be=[p for p in P if not(p[0]==s and len(p)>1 and p[1]==X)]
            a=mx([S.form(q) for q in al]);A=powom(a);bt=[S.form(q) for q in be];b=mx(bt)
            if cmp(b,A)<0:r=A;S.case=1
            elif prim(b) and all(S.follows(q,s) for q,t in zip(be,bt) if t==b):r=b;S.case=2
            else:r=mul(b,W);S.case=3
            S.cases=getattr(S,'cases',[])+[S.case]
        S.t[X]=r;return r
    def heads(S,F):
        o=set();todo=list(F)
        while todo:
            f=todo.pop()
            i=next((i for i,x in enumerate(f) if isinstance(x,str) or S.T(x)!=ONE),None)
            if i is not None and isinstance(f[i],str) and S.N[f[i]][0] is None:todo+=[f[:i]+p+f[i+1:] for p in S.N[f[i]][1]]
            else:o.add(f)
        return o
    def sup(S,f):
        t=[]
        for x in f:
            if isinstance(x,str):return t,S.N[x][0]
            t.append(x)
            if S.T(x)!=ONE:return t,'B'
        return t,None
    def step(S,F):
        g={}
        todo=list(F)
        while todo:
            f=todo.pop()
            if isinstance(f[0],int):g.setdefault(f[0],set()).add(f[1:])
            else:todo+=[p+f[1:] for p in S.N[f[0]][1]]
        return g
    def union(S,F):
        F=S.heads(F);key=frozenset(F)
        if key in S.u:return S.u[key]
        S.u[key]=r=S.union0(F);return r
    def union0(S,F):
        if () in F:assert F=={()};return ONE
        sp={f:S.sup(f) for f in F};L=max(len(t) for t,_ in sp.values())+2
        ex=lambda p:tuple(p[0])+((p[1],)*(L-len(p[0])) if isinstance(p[1],int) else ())
        e={f:ex(p) for f,p in sp.items()};w=max(e.values());R2={f for f in F if e[f]==w};R1=F-R2
        end=sp[next(iter(R2))][1];tail=mx([S.form(f) for f in R2]) if isinstance(end,int) else None
        tot=();i=0
        while True:
            if tail is not None and not R1:return add(tot,tail)
            if () in R1|R2:assert R1|R2=={()};return add(tot,ONE)
            c=w[i] if i<len(w) else end;g1,g2=S.step(R1),S.step(R2)
            for b in sorted(set(g1)|set(g2)):
                assert b<=c
                if b<c:tot=add(tot,mul(S.union(g1.get(b,set())|g2.get(b,set())),S.T(b)))
            R1,R2=S.heads(g1.get(c,set())),S.heads(g2.get(c,set()))
            if S.T(c)!=ONE:return add(tot,mul(S.union(R1|R2),S.T(c)))
            i+=1
    def partial(S,X,M):
        s,_=S.N[X];tot=();Q={(X,)};o=[]
        for i in range(M):
            g=S.step(Q)
            for b in sorted(g):
                assert b<=s
                if b<s:tot=add(tot,mul(S.union(g[b]),S.T(b)))
            Q=S.heads(g.get(s,set()));o.append(tot)
        return o
# letters and arities; 1, 4, 8 are blocks (arity 0), 3 and 6 are the letters of the paths
AR={0:0,1:0,2:2,3:2,4:0,5:2,6:2,7:0,8:0};BL=(1,4,8);SP=(3,6)
def rand(R):
    N={};names=[]
    def term(bound,d):
        nt=[X for X in names if bound is None or (N[X][0] is not None and N[X][0]<=bound)]
        if nt and R.random()<.45:return (R.choice(nt),)
        c=R.choice([c for c in AR if (bound is None or c<=bound) and (d>0 or AR[c]==0)])
        if AR[c]==0:return (c,)
        return (c,)+term(bound if c==bound else None,d-1)+term(None,d-1)
    for i in range(R.choice([1,2,3])):
        s=R.choice(SP);X='X%d'%i
        P=[(s,X)+term(None,1) for _ in range(R.choice([1,1,2]))]+[term(s,2) for _ in range(R.choice([1,2,3]))]
        N[X]=(s,P);names.append(X)
    N['S']=(None,[term(None,2) for _ in range(R.choice([1,2,3,4]))])
    return N
# grammars for the types of blocks: name -> (type, nonterminals, start form)
H=[(TWO,{},[(0,),(7,)]),(W,{'a':(3,[(3,'a',0),(0,)])},[('a',)]),(add(W,ONE),{'a':(3,[(3,'a',0),(0,)])},[(0,'a'),(7,)]),
   (((TWO,1),),{'a':(3,[(3,'a',0),(0,)]),'b':(3,[(3,'b',0),(2,0,'a')])},[('b',)]),
   (((W,1),),{'a':(3,[(3,'a',0),(0,)]),'c':(3,[(3,'c','a'),(0,)])},[('c',)]),
   (add(((W,2),),W),{'a':(3,[(3,'a',0),(0,)]),'c':(3,[(3,'c','a'),(0,)])},[(0,'c'),(2,'c'),(7,'a')])]
def subst(N,ch):
    M={}
    f=lambda p:sum([(x,'H%d'%x) if x in ch else (x,) for x in p],())
    for X,(s,P) in N.items():M[X]=(s,[f(p) for p in P])
    for x,k in ch.items():
        r=lambda p:tuple('H%d%s'%(x,y) if isinstance(y,str) else y for y in p)
        for Y,(s,P) in H[k][1].items():M['H%d%s'%(x,Y)]=(s,[r(p) for p in P])
        M['H%d'%x]=(None,[r(p) for p in H[k][2]])
    return M
if __name__=='__main__':
    for t,n,s in H:
        assert G(dict(n,S=(None,s)),{}).typ('S')==t
    seed,sec=int(sys.argv[1]),float(sys.argv[2]);R=random.Random(seed);t0=time.time();n=bad=up=low=rec=0;cs={};ex=[]
    while time.time()-t0<sec:
        N=rand(R);ch={x:R.randrange(len(H)) for x in BL};g=G(N,{x:H[k][0] for x,k in ch.items()});h=G(subst(N,ch),{});n+=1
        for X in N:
            if g.typ(X)!=h.typ(X):
                bad+=1
                if bad<3:print('DIFF',N,ch,X,show(g.typ(X)),show(h.typ(X)))
        for c in getattr(g,'cases',[]):cs[c]=cs.get(c,0)+1
        for X,(s,P) in N.items():
            if s is None:continue
            rec+=1;q=g.partial(X,7);v=g.typ(X)
            if any(cmp(a,v)>=0 for a in q):
                up+=1
                if up<3:print('TOO BIG',N,ch,X,show(v),show(q[-1]))
            al=[g.form(p[2:]) for p in P if p[0]==s and p[1:2]==(X,)];be=[g.form(p) for p in P if not(p[0]==s and p[1:2]==(X,))];a,b=mx(al),mx(be)
            # lower bound: a^3 (case 1), b*2 (case 3)
            if v==mul(b,W) and v!=b:ok=cmp(q[-1],mul(b,TWO))>=0 or v==powom(a)
            elif v==powom(a):ok=cmp(q[-1],mul(a,a))>=0
            else:ok=True
            if not ok:
                low+=1
                if low<3:print('TOO SMALL',N,ch,X,show(v),show(q[-1]))
        if len(show(g.typ('S')))>40 and len(ex)<2:ex.append(show(g.typ('S')))
    print('grammars',n,'differences',bad,'cases',cs,'recursive',rec,'partial sums too big',up,'too small',low);print(ex)
