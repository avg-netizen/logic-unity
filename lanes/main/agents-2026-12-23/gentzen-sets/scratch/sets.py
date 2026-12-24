# sets.py: the reduction for PAT with set variables, set terms {x : A} (A without set quantifiers), induction for all formulas (a computation, no proof)
# terms   ('c',n) ('f',i) ('b',k) ('S',t) ('+',s,t) ('*',s,t);  set terms ('F',i) ('B',j) ('C',A): {x : A}, x = number variable 0 of A
# formulas ('=',s,t) ('!',s,t) ('&',A,B) ('|',A,B) ('A',F) ('E',F) number quantifiers; ('e',t,X) ('n',t,X) membership; ('Q',F) ('P',F) set quantifiers for all, exists
import random,sys
from functools import lru_cache,cmp_to_key
sys.setrecursionlimit(200000)
MODE=set()                      # deliberate errors, see tests.py
class N(tuple):                 # shared nodes with a stored hash
    tab={}
    def __new__(c,*a):
        x=tuple.__new__(c,a); x.h=tuple.__hash__(x); return c.tab.setdefault(x,x)
    def __hash__(s): return s.h
C_=lru_cache(None)
Z=('c',0); S=lambda t:('S',t); EMP=('C',('!',Z,Z))
BIND={'A':(1,0),'E':(1,0),'C':(1,0),'Q':(0,1),'P':(0,1)}
def closed(t): return t[0]=='c' or (t[0] in 'S+*' and all(closed(x) for x in t[1:]))
def val(t):
    k=t[0]
    return t[1] if k=='c' else val(t[1])+1 if k=='S' else val(t[1])+val(t[2]) if k=='+' else val(t[1])*val(t[2])
@C_
def nf(x):
    if x[0] in 'cfbFB': return x
    if x[0] in 'S+*' and closed(x): return ('c',val(x))
    return (x[0],)+tuple(nf(y) for y in x[1:])
NEG={'=':'!','!':'=','&':'|','|':'&','A':'E','E':'A','e':'n','n':'e','Q':'P','P':'Q'}
@C_
def neg(A): return (NEG[A[0]],)+(A[1:] if A[0] in '=!en' else tuple(neg(B) for B in A[1:]))
@C_
def sub(x,k,j,t,X):             # t for the number variable k, X for the set variable j (closed both, so nothing is lifted)
    c=x[0]
    if c=='b': return t if t and x[1]==k else x
    if c=='B': return X if X and x[1]==j else x
    if c in 'cfF': return x
    dk,dj=BIND.get(c,(0,0))
    return (c,)+tuple(sub(y,k+dk,j+dj,t,X) for y in x[1:])
def inst(t,F): return sub(F,0,0,t,None)
def instS(X,F): return sub(F,0,0,None,X)
@C_
def fv(x):
    if x[0] in 'fF': return frozenset([x])
    if x[0] in 'cbB': return frozenset()
    return frozenset().union(*[fv(y) for y in x[1:]])
@C_
def lc(x,k=0,j=0):              # no loose bound variable; set terms contain no set quantifier
    c=x[0]
    if c=='b': return x[1]<k
    if c=='B': return x[1]<j
    if c in 'cfF': return True
    if c=='C' and sh(x[1]) and 'impred' not in MODE: return False
    dk,dj=BIND.get(c,(0,0)); return all(lc(y,k+dk,j+dj) for y in x[1:])
@C_
def sh(A):                      # height above the formulas without set quantifiers; 0 = arithmetical. Not changed by assignments
    c=A[0]
    if c in 'en' and 'impred' in MODE and A[2][0]=='C' and sh(A[2][1]): return sh(A[2][1])+1   # only for the deliberate error
    if c in '=!en': return 0
    if c in 'QP': return sh(A[1])+1
    m=max(sh(B) for B in A[1:]); return m+1 if m else 0
@C_
def fr(A):                      # finite rank of an arithmetical formula; set variables count 0, so an assignment can raise it
    c=A[0]
    if c in '=!': return 0
    if c in 'en': return 1+(fr(A[2][1]) if A[2][0]=='C' else 0)
    return 1+max(fr(B) for B in A[1:])
def true(A): return A[0] in '=!' and closed(A[1]) and closed(A[2]) and ((val(A[1])==val(A[2]))==(A[0]=='='))
def false(A): return A[0] in '=!' and true(neg(A))
def good(X): return isinstance(X,tuple) and X[0]=='C' and not fv(X) and lc(X)
def nrm(X): return nf(X) if good(X) else EMP
# ---- ordinals: decreasing tuples of (b,c) = phi(b,c), b in 0,1; phi(0,c) = omega^c, phi(1,c) = epsilon_c
@C_
def cp(p,q):
    if p==q: return 0
    if p[0]==q[0]: return cmp(p[1],q[1])
    if p[0]>q[0]: return -cp(q,p)
    return cmp(p[1],(q,)) or -1
@C_
def cmp(a,b):
    if a is b: return 0
    for p,q in zip(a,b):
        c=cp(p,q)
        if c: return c
    return (len(a)>len(b))-(len(a)<len(b))
def nsum(a,b): return N(*sorted(a+b,key=cmp_to_key(cp),reverse=True))
O0=N(); ONE=N(N(0,O0)); OM=N(N(0,ONE))
def suc(a): return nsum(a,ONE)
def w(a): return N(N(0,suc(a)))                # omega^(a+1): never a fixed point, so always in normal form
def e(a): return w(a) if 'noeps' in MODE else N(N(1,suc(a)))          # epsilon_(a+1)
@C_
def onf(a): return all(onf(p[1]) and cmp(p[1],(p,))<0 for p in a) and all(cp(p,q)>=0 for p,q in zip(a,a[1:]))
def lt(a,b): return cmp(a,b)<0
TOP=N(N(1,N(N(1,O0))))              # phi(1,epsilon_0)
def nat(n): return N(*[N(0,O0)]*n)
# ---- derivations: ax j s t u v | axs s t X | or i A B d | and A B d0 d1 | ex F t d | all F a d | ind F a t d0 d1 | K C d0 d1 | mem t F d | nmem t F d | exS F X d | allS F a d
def shape(j,s,t,u,v):
    q=lambda a,b:('=',a,b); n=lambda a,b:('!',a,b)
    return [[q(s,t),n(s,t)],[q(t,t)],[n(s,t),n(s,u),q(t,u)],[n(s,t),q(S(s),S(t))],[n(s,t),n(u,v),q(('+',s,u),('+',t,v))],[n(s,t),n(u,v),q(('*',s,u),('*',t,v))],
      [n(S(s),Z)],[n(S(s),S(t)),q(s,t)],[q(('+',t,Z),t)],[q(('+',t,S(u)),S(('+',t,u)))],[q(('*',t,Z),Z)],[q(('*',t,S(u)),('+',('*',t,u),t))]][j]
def parts(d):                   # principal formulas, and for each premise the formulas used up
    k=d[0]
    if k=='or': return [('|',d[2],d[3])],[(d[4],[d[2+d[1]]])]
    if k=='and': return [('&',d[1],d[2])],[(d[3],[d[1]]),(d[4],[d[2]])]
    if k=='ex': return [('E',d[1])],[(d[3],[inst(d[2],d[1])])]
    if k=='exS': return [('P',d[1])],[(d[3],[instS(d[2],d[1])])]
    if k=='all': return [('A',d[1])],[(d[3],[inst(('f',d[2]),d[1])])]
    if k=='allS': return [('Q',d[1])],[(d[3],[instS(('F',d[2]),d[1])])]
    if k=='mem': return [('e',d[1],('C',d[2]))],[(d[3],[inst(d[1],d[2])])]
    if k=='nmem': return [('n',d[1],('C',d[2]))],[(d[3],[neg(inst(d[1],d[2]))])]
    if k=='ind': a=('f',d[2]); return [inst(d[3],d[1])],[(d[4],[inst(Z,d[1])]),(d[5],[neg(inst(a,d[1])),inst(S(a),d[1])])]
    if k=='K': return [],[(d[2],[d[1]]),(d[3],[neg(d[1])])]
@C_
def need(d):
    if d[0]=='ax': return frozenset(shape(*d[1:]))
    if d[0]=='axs': return frozenset([('!',d[1],d[2]),('n',d[1],d[3]),('e',d[2],d[3])])
    P,Q=parts(d); return frozenset(P).union(*[need(x)-set(U) for x,U in Q])
@C_
def der(d):
    k=d[0]
    if k in('ax','axs'): return all(lc(t) for t in d[1:] if isinstance(t,tuple))
    P,Q=parts(d)
    if not(all(lc(A) for A in P) and all(der(x) and all(lc(A) for A in U) for x,U in Q)): return False
    if k in('ex','exS') and not lc(d[2]): return False
    if k in('all','allS','ind'):
        a=('F' if k=='allS' else 'f',d[2]); x,U=Q[-1]
        return a not in fv(d[1]) and all(a not in fv(X) for X in need(x)-set(U))
    return True
@C_
def dO(d):
    k=d[0]
    if k=='ax': return ONE
    if k=='axs': return ONE if 'axs1' in MODE else OM
    s=O0
    for x,_ in parts(d)[1]: s=nsum(s,dO(x))
    return w(s) if k=='ind' else suc(s)
@C_
def dh(d):                      # largest set height of a cut or induction formula
    if d[0] in('ax','axs'): return 0
    return max([dh(x) for x,_ in parts(d)[1]]+([sh(d[1])] if d[0] in('K','ind') else []))
# ---- closed trees: sL d p | sK C T U | sR T | sE T | sI C (identity: C, not C) | sJ C m (its premise)
def upd(p,a,m): return tuple(sorted({**dict(p),a:m}.items()))
@C_
def ev(p,x):
    q=dict(p)
    def go(x):
        if x[0]=='f': return ('c',q.get(x,0))
        if x[0]=='F': return nrm(q.get(x,EMP))
        if x[0] in 'cbB': return x
        return (x[0],)+tuple(go(y) for y in x[1:])
    return nf(go(x))
CJ='&AQe'; DJ='|EPn'
@C_
def Sub(P,m):
    k=P[0]
    if k in '&|': return P[1+(m!=0)]
    if k in 'AE': return nf(inst(('c',m if isinstance(m,int) else 0),P[1]))
    if k in 'QP': return nf(instS(nrm(m),P[1]))
    B=nf(inst(P[1],P[2][1])); return B if k=='e' else neg(B)
@C_
def InS(T):
    k=T[0]
    if k=='sL': return frozenset(X for X in (ev(T[2],Y) for Y in need(T[1])) if not false(X))
    if k in('sR','sE'): return InS(T[1])
    if k=='sI': return frozenset(X for X in (T[1],neg(T[1])) if not false(X))
    if k=='sJ': return frozenset(X for X in (Sub(T[1],T[2]),neg(T[1])) if not false(X))
    return (InS(T[2])-{T[1]})|(InS(T[3])-{neg(T[1])})
@C_
def tO(T):
    k=T[0]
    if k=='sL': return dO(T[1])
    if k=='sR': return w(tO(T[1]))
    if k=='sE': return e(tO(T[1]))
    if k=='sI': return nat(2*fr(T[1])+1)
    if k=='sJ': return nat(2*fr(T[1]))
    return nsum(tO(T[2]),tO(T[3]))
@C_
def upper(T): return T[0] in('sL','sI','sJ') or (T[0]=='sR' and upper(T[1])) or (T[0]=='sK' and upper(T[2]) and upper(T[3]))
@C_
def th(T):                      # rank bound of an upper tree (no sE): set heights
    k=T[0]
    return dh(T[1]) if k=='sL' else 0 if k in('sI','sJ') else max(th(T[1])-1,0) if k=='sR' else max(th(T[2]),th(T[3]),sh(T[1]))
@C_
def lower(T): return (T[0]=='sE' and upper(T[1]) and th(T[1])==0) or (T[0]=='sR' and lower(T[1])) or (T[0]=='sK' and sh(T[1])==0 and lower(T[2]) and lower(T[3]))
@C_
def tn(T):                      # rank bound of a lower tree: finite ranks
    k=T[0]; return 0 if k=='sE' else max(tn(T[1])-1,0) if k=='sR' else max(tn(T[2]),tn(T[3]),fr(T[1]))
@C_
def hdr(T):                     # kind, formula, witness; 0 axiom, 1 conjunctive, 2 disjunctive, 3 repetition, 4 cut
    t=T[0]
    if t=='sL':
        d,p=T[1:]; k=d[0]
        if k=='ax': return (0,next(X for X in (ev(p,Y) for Y in shape(*d[1:])) if true(X)),0)
        if k=='axs': X=ev(p,('!',d[1],d[2])); return (0,X,0) if true(X) else (3,0,0)
        if k in('ind','K'): return (3,0,0)
        P=ev(p,parts(d)[0][0])
        if k=='or': return (2,P,d[1])
        if k=='ex': return (2,P,ev(p,d[2])[1])
        if k=='exS': return (2,P,nf(d[2]) if 'raw' in MODE else ev(p,d[2]))   # raw: the set term without the assignment
        return (2 if k=='nmem' else 1,P,0)
    if t=='sI':
        C=T[1]
        if C[0] in '=!': return (0,C if true(C) else neg(C),0)
        return (1,C if C[0] in CJ else neg(C),0)
    if t=='sJ': return (2,neg(T[1]),T[2])
    if t in('sR','sE'):
        h=hdr(T[1]); return (3,0,0) if h[0]==4 else h
    C,h,g=T[1],hdr(T[2]),hdr(T[3])
    if not(h[0]<3 and h[1]==C): return h
    if h[0]==0: return (3,0,0)
    if not(g[0]<3 and g[1]==neg(C)): return g
    return (4,Sub(C,h[2] if h[0]==2 else g[2]),0)
def eig_(T):
    if T[0]=='sL': return ('f' if T[1][0]=='all' else 'F',T[1][2]) if T[1][0] in('all','allS') else None
    if T[0] in('sR','sE'): return eig_(T[1])
    if T[0]!='sK': return None
    g=hdr(T[2]); return eig_(T[2]) if not(g[0]<3 and g[1]==T[1]) else eig_(T[3])
def every(T,a,m): return N('sL',T[1],upd(T[2],a,m)) if T[0]=='sL' else T if T[0] in('sI','sJ') else N(T[0],every(T[1],a,m)) if T[0] in('sR','sE') else N('sK',T[1],every(T[2],a,m),every(T[3],a,m))
def ch(m,T):
    a=eig_(T) if 'leaves' in MODE and hdr(T)[0]==1 else None      # error: the value goes to every leaf
    return every(ch_(m,T),a,(nrm(m) if a[0]=='F' else m if isinstance(m,int) else 0)) if a else ch_(m,T)
def ch_(m,T):
    t=T[0]
    if t=='sL':
        d,p=T[1:]; k=d[0]
        if k=='axs': return N('sI',ev(p,('e',d[2],d[3])))
        if k=='or': return N('sL',d[4],p)
        if k=='and': return N('sL',d[3+(m!=0)],p)
        if k in('ex','exS','mem','nmem'): return N('sL',d[3],p)
        if k=='all': return N('sL',d[3],upd(p,('f',d[2]),m if isinstance(m,int) else 0))
        if k=='allS': return N('sL',d[3],upd(p,('F',d[2]),nrm(m)))
        if k=='ind':
            x=N('sL',d[4],p)
            for i in range(ev(p,d[3])[1]): x=N('sK',Sub(('A',ev(p,d[1])),i),x,N('sL',d[5],upd(p,('f',d[2]),i)))
            return x
        return N('sK',ev(p,d[1]),N('sL',d[2],p),N('sL',d[3],p))
    if t=='sI': C=hdr(T)[1]; return N('sJ',C,(1 if m!=0 else 0) if C[0]=='&' else 0 if C[0]=='e' else nrm(m) if C[0]=='Q' else m if isinstance(m,int) else 0)
    if t=='sJ': return N('sI',Sub(T[1],T[2]))
    if t=='sR':
        h=hdr(T[1]); return N('sK',h[1],N('sR',ch(0,T[1])),N('sR',ch(1,T[1]))) if h[0]==4 else N('sR',ch(m,T[1]))
    if t=='sE':
        h=hdr(T[1])
        if h[0]!=4: return N('sE',ch(m,T[1]))
        x=N('sK',h[1],N('sE',ch(0,T[1])),N('sE',ch(1,T[1])))
        for _ in range(fr(h[1])-(1 if 'fewR' in MODE else 0)): x=N('sR',x)
        return x
    C,U,V=T[1:]; h,g=hdr(U),hdr(V)
    if not(h[0]<3 and h[1]==C): return N('sK',C,ch(m,U),V)
    if h[0]==0: return V
    if not(g[0]<3 and g[1]==neg(C)): return N('sK',C,U,ch(m,V))
    x=h[2] if h[0]==2 else g[2]
    return N('sK',C,ch(x,U),V) if m==0 else N('sK',C,U,ch(x,V))
def fclosed(A): return not fv(A) and lc(A) and nf(A)==A
def step(T,rnd):
    """checks the claim of the step lemma at T; returns the kind and the premises looked at"""
    M=InS(T); k,P,x=hdr(T); lo=lower(T); assert lo or upper(T),'tree'
    r=tn if lo else th
    assert not any(false(X) for X in M),'false literal'; assert all(fclosed(X) for X in M),'closed'; assert onf(tO(T)) and lt(tO(T),TOP),'normal form, below phi(1,epsilon_0)'
    if k==0: assert true(P) and P in M,'axiom'; return k,[]
    if k<3: assert P in M and P[0] in (CJ if k==1 else DJ),'principal'
    if k==4: assert fclosed(P) and ((sh(P)==0 and fr(P)<tn(T)) if lo else sh(P)<=max(th(T)-1,0)),'cut rank'
    ms=[0,1] if k==4 else [0]
    if k==1: ms=[rnd.setc() for _ in range(2)]+[EMP] if P[0]=='Q' else [0,1,random.randrange(5)] if P[0]=='A' else [0,1] if P[0]=='&' else [0]
    out=[]
    for m in ms:
        U=ch(m,T); add={1:lambda:{Sub(P,m)},2:lambda:{Sub(P,x)},3:lambda:set(),4:lambda:{P if m==0 else neg(P)}}[k]()
        assert InS(U)<=M|add,'end sequent'; assert lt(tO(U),tO(T)),'ordinal'
        assert (lower(U) if lo else upper(U)) and r(U)<=r(T),'rank'
        out.append(U)
    return k,out
def start(d,p=()):
    T=N('sL',d,p)
    for _ in range(dh(d)): T=N('sR',T)
    T=N('sE',T); assert lower(T) and tn(T)==0; return T
