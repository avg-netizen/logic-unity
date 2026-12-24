# Small tests for CANONICAL.md. Definitions: paper-read/scratch/defs.py (programmed from finite-paper/PROOF.md).
import sys, random
sys.path.insert(0, '../../paper-read/scratch'); sys.dont_write_bytecode = True
from defs import *
random.seed(5)
W=om(ONE); TWO=((),2,()); WW=om(W); E=[ONE,W,om(TWO),WW,om(add(W,ONE)),om(add(W,W)),om(om(TWO)),om(WW),om(((),3,())),om(add(WW,W))]   # exponents w^a (one power); other exponents give iterated powers
def Te(e): return AX([],read(1,(0,)+tg(1,pw(e))))[3]            # tree of the exponent e >= 1
# terms: 'c', ('g',x), ('f',e,x,y,z) e index in E, ('h',x,y)
def size(t): return 1 if t=='c' else 1+sum(size(x) for x in t[1:] if not isinstance(x,int))
TE=[Te(e) for e in E]
@memo
def le(s,t):
    if s=='c': return True
    if t=='c': return False
    k=2 if t[0]=='f' else 1
    if any(le(s,x) for x in t[k:]): return True
    return s[0]==t[0] and (s[0]!='f' or emb(TE[s[1]],TE[t[1]])) and all(le(x,y) for x,y in zip(s[k:],t[k:]))
def mk(P,Q,c): return M(P,Q,[a for a,e in c],digits(len(c),0,[(a,e) for a,e in c]))
@memo
def G(t):                                                        # the new sources
    if t=='c': return M(S,S,[],[])
    if t[0]=='g': return R(G(t[1]))
    return mk(G(t[2]),G(t[3]),[(G(t[4]),E[t[1]])])
@memo
def G0(t):                                                       # the sources of KtcLow on c, g, h, f
    if t=='c': return M(S,S,[S],[0])
    if t[0]=='g': return R(G0(t[1]))
    if t[0]=='h': return M(S,S,[G0(t[1]),G0(t[2])],[0,1])
    return M(G0(t[2]),G0(t[3]),[G0(t[4])],[0])
def rt(n,syms,ne):
    if n<=1: return 'c'
    s=random.choice(syms)
    if s=='g': return ('g',rt(n-1,syms,ne))
    k=3 if s=='f' else 2; c=[0]*k
    for _ in range(n-1): c[random.randrange(k)]+=1
    a=tuple(rt(m,syms,ne) for m in c)
    return ('f',random.randrange(ne))+a if s=='f' else ('h',)+a
def terms(N,m,syms,ne): return sorted({rt(random.randint(1,m),syms,ne) for _ in range(N)},key=repr)
def pairs(L,g,N):
    pos=bad=0; ex=None
    for _ in range(N):
        s,t=random.choice(L),random.choice(L)
        if size(s)>size(t) and random.random()<.9: s,t=t,s
        if emb(sh(g(s)),sh(g(t))):
            pos+=1
            if not le(s,t):
                bad+=1
                if ex is None or size(s)+size(t)<size(ex[0])+size(ex[1]): ex=(s,t)
    return pos,bad,ex
L=terms(6000,9,'gf',len(E))
print('G on c,g,f_e: terms',len(L),'canonical',sum(canon(G(t))==G(t) for t in L),'legal',sum(legal(G(t)) for t in L))
print('exponent trees: pairs s<t with tree s not in tree t:',sum(nc(E[i],E[j])<0 and not emb(TE[i],TE[j]) for i in range(len(E)) for j in range(len(E))))
print('pairs: embedded, false, example',pairs(L,G,200000))
L1=terms(3000,8,'gf',1); print('one exponent: terms',len(L1),pairs(L1,G,200000))
s4=[t for t in terms(3000,7,'gf',1) if size(t)<=6]
print('all pairs of',len(s4),'terms: false',sum(emb(sh(G(s)),sh(G(t))) and not le(s,t) for s in s4 for t in s4),'missed',sum(le(s,t) and not emb(sh(G(s)),sh(G(t))) for s in s4 for t in s4))
P=s4[:40]
print('codes: parse(print) printed again is the same tape, same tree:',sum((lambda U:(lambda q:q is not None and prt(q)==U and sh(q)==sh(G(t)))(parse(U)))(prt(G(t))) for t in P if len(prt(G(t)))<900),'of',sum(len(prt(G(t)))<900 for t in P))
L2=terms(4000,8,'ghf',1); print('old sources on c,g,h,f: terms',len(L2),'canonical',sum(canon(G0(t))==G0(t) for t in L2))
for sy in ['g','gf','h']:
    X=terms(2000,8,sy,1); print('  only c and',sy,':',len(X),'canonical',sum(canon(G0(t))==G0(t) for t in X))
# attempts for h with canonical sources
val0=lambda t,g: ev(g(t),0)
def H1(g,x,y):      # sorted by cases, a third term with an exponent that shows the case
    a,b=g(x),g(y)
    return mk(S,S,[(a,W),(b,TWO),(S,TWO)]) if cmpE(ev(a,0),ev(b,0))>=0 else mk(S,S,[(b,TWO),(a,W),(S,W)])
def H2(g,x,y): return mk(S,S,[(mk(g(x),g(y),[(S,ONE)]),ONE),(g(y),ONE)])   # f(x,y,.) >= y
def H3(g,x,y):      # two sums, each headed by f(x,y,.)
    p=mk(g(x),g(y),[(S,ONE)]); return mk(mk(S,S,[(p,ONE),(g(x),ONE)]),mk(S,S,[(p,ONE),(g(y),ONE)]),[])
for name,H in [('by cases',H1),('f(x,y) first',H2),('two sums',H3)]:
    @memo
    def g(t):
        if t=='c': return M(S,S,[],[])
        if t[0]=='h': return H(g,t[1],t[2])
        if t[0]=='g': return R(g(t[1]))
        return mk(g(t[2]),g(t[3]),[(g(t[4]),ONE)])
    X=terms(3000,8,'hhf',1); r=pairs(X,g,300000)
    print('h',name,': terms',len(X),'canonical',sum(canon(g(t))==g(t) for t in X),'embedded, false, example',r)
    if name=='by cases':
        Y=[t for t in terms(400,5,'gf',1)]; hit=[]
        for x in Y:
            for y in Y:
                u=('h',x,y)
                for v in (('h',('h','c','c'),('h',('h','c',y),('h',x,'c'))),('h',('h',('h','c',y),('h',x,'c')),('h','c','c'))):
                    if emb(sh(g(u)),sh(g(v))) and not le(u,v): hit.append((size(u)+size(v),repr((u,v)),canon(g(u))==g(u) and canon(g(v))==g(v)))
        print('    built examples:',len(hit),min(hit) if hit else None)
# the class of CANONICAL.md: c, g, f (exponent 1), and k_e(x) = move s s [x^e], e = w^a, a >= 1; here ('h', x, i) with i the index of e
@memo
def lk(s,t):
    if s=='c': return True
    if t=='c': return False
    ch=lambda t: t[2:] if t[0]=='f' else t[1:2]
    if any(lk(s,x) for x in ch(t)): return True
    return s[0]==t[0] and (s[0]!='k' or emb(TE[s[2]],TE[t[2]])) and all(lk(x,y) for x,y in zip(ch(s),ch(t)))
@memo
def Gk(t):
    if t=='c': return M(S,S,[],[])
    if t[0]=='g': return R(Gk(t[1]))
    if t[0]=='k': return mk(S,S,[(Gk(t[1]),E[t[2]])])
    return mk(Gk(t[2]),Gk(t[3]),[(Gk(t[4]),ONE)])
def rk(n):
    if n<=1: return 'c'
    s=random.choice('gfk')
    if s=='g': return ('g',rk(n-1))
    if s=='k': return ('k',rk(n-1),random.randrange(1,len(E)))
    c=[0]*3
    for _ in range(n-1): c[random.randrange(3)]+=1
    return ('f',0)+tuple(rk(m) for m in c)
X=sorted({rk(random.randint(1,8)) for _ in range(8000)},key=repr); pos=bad=0
for _ in range(400000):
    s,t=random.choice(X),random.choice(X)
    if len(repr(s))>len(repr(t)): s,t=t,s
    if emb(sh(Gk(s)),sh(Gk(t))): pos+=1; bad+=not lk(s,t)
print('c,g,f,k_e: terms',len(X),'canonical',sum(canon(Gk(t))==Gk(t) for t in X),'embedded, false',pos,bad)
