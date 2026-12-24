# proto.py: prototype of the reduction step of PLAN.md on random derivations (a computation, no proof)
import random,sys
from functools import lru_cache
sys.setrecursionlimit(100000)
# terms: ('c',n) ('f',i) ('b',i) ('S',t) ('+',s,t) ('*',s,t);  formulas: ('=',s,t) ('!',s,t) ('&',A,B) ('|',A,B) ('A',F) ('E',F)
Z=('c',0)
def isT(x): return x[0] in 'cfbS+*'
def closed(t): return t[0]=='c' or (t[0] in 'S+*' and all(closed(x) for x in t[1:]))
def val(t):
    k=t[0]
    return t[1] if k=='c' else 0 if k in 'fb' else val(t[1])+1 if k=='S' else val(t[1])+val(t[2]) if k=='+' else val(t[1])*val(t[2])
def nf(x):
    if x[0] in 'cfb': return x
    if isT(x) and closed(x): return ('c',val(x))
    return (x[0],)+tuple(nf(y) for y in x[1:])
def neg(A):
    k=A[0]
    if k in '=!': return ('!' if k=='=' else '=',)+A[1:]
    return ({'&':'|','|':'&','A':'E','E':'A'}[k],)+tuple(neg(B) for B in A[1:])
def rk(A): return 0 if A[0] in '=!' else 1+max(rk(B) for B in A[1:])
def inst(k,t,x):
    if x[0]=='b': return t if x[1]==k else x
    if x[0] in 'cf': return x
    if x[0] in 'AE': return (x[0],inst(k+1,t,x[1]))
    return (x[0],)+tuple(inst(k,t,y) for y in x[1:])
def sbF(a,m,x):
    if x[0]=='f': return ('c',m) if x[1]==a else x
    if x[0] in 'cb': return x
    return (x[0],)+tuple(sbF(a,m,y) for y in x[1:])
def fv(x):
    if x[0]=='f': return {x[1]}
    if x[0] in 'cb': return set()
    return set().union(*[fv(y) for y in x[1:]])
def lit(A): return A[0] in '=!'
def true(A): return lit(A) and closed(A[1]) and closed(A[2]) and ((val(A[1])==val(A[2]))==(A[0]=='='))
def false(A): return lit(A) and true(neg(A))
S=lambda t:('S',t)
def shape(j,s,t,u,v):
    e=lambda a,b:('=',a,b); n=lambda a,b:('!',a,b)
    return [[e(s,t),n(s,t)],[e(t,t)],[n(s,t),n(s,u),e(t,u)],[n(s,t),e(S(s),S(t))],[n(s,t),n(u,v),e(('+',s,u),('+',t,v))],[n(s,t),n(u,v),e(('*',s,u),('*',t,v))],
      [n(S(s),Z)],[n(S(s),S(t)),e(s,t)],[e(('+',t,Z),t)],[e(('+',t,S(u)),S(('+',t,u)))],[e(('*',t,Z),Z)],[e(('*',t,S(u)),('+',('*',t,u),t))]][j]
# derivations: ax j s t u v | or i A B d | and A B d0 d1 | ex A t d | all A a d | ind A a t d0 d1 | K C d0 d1 | R d (rank-lowering node)
rem=lambda N,*Xs:N-{nf(X) for X in Xs}
@lru_cache(None)
def need(d):
    k=d[0]
    if k=='ax': return frozenset(nf(L) for L in shape(*d[1:]) if not false(L))
    if k=='or': return frozenset({nf(('|',d[2],d[3]))})|rem(need(d[4]),d[2+d[1]])
    if k=='and': return frozenset({nf(('&',d[1],d[2]))})|rem(need(d[3]),d[1])|rem(need(d[4]),d[2])
    if k=='ex': return frozenset({nf(('E',d[1]))})|rem(need(d[3]),inst(0,d[2],d[1]))
    if k=='all': return frozenset({nf(('A',d[1]))})|rem(need(d[3]),inst(0,('f',d[2]),d[1]))
    if k=='ind': return frozenset(X for X in [nf(inst(0,d[3],d[1]))] if not false(X))|rem(need(d[4]),inst(0,Z,d[1]))|rem(need(d[5]),neg(inst(0,('f',d[2]),d[1])),inst(0,S(('f',d[2])),d[1]))
    if k=='K': return rem(need(d[2]),d[1])|rem(need(d[3]),neg(d[1]))
    return need(d[1])
def ok(d):
    k=d[0]
    if k=='ax': return True
    if k=='or': return ok(d[4])
    if k=='and': return ok(d[3]) and ok(d[4])
    if k=='ex': return ok(d[3])
    if k=='all': return ok(d[3]) and d[2] not in fv(d[1]) and all(d[2] not in fv(X) for X in rem(need(d[3]),inst(0,('f',d[2]),d[1])))
    if k=='ind': return ok(d[4]) and ok(d[5]) and d[2] not in fv(d[1]) and all(d[2] not in fv(X) for X in rem(need(d[5]),neg(inst(0,('f',d[2]),d[1])),inst(0,S(('f',d[2])),d[1])))
    if k=='K': return ok(d[2]) and ok(d[3])
    return ok(d[1])
def nsum(a,b): return tuple(sorted(a+b,reverse=True))
ONE=((),)
@lru_cache(None)
def o(d):
    k=d[0]
    if k=='ax': return ONE
    if k=='or': return nsum(o(d[4]),ONE)
    if k in('ex','all'): return nsum(o(d[3]),ONE)
    if k=='and': return nsum(nsum(o(d[3]),o(d[4])),ONE)
    if k=='ind': return (nsum(o(d[4]),o(d[5])),)
    if k=='K': return nsum(o(d[2]),o(d[3]))
    return (o(d[1]),)
def dg(d):
    k=d[0]
    if k=='ax': return 0
    if k=='or': return dg(d[4])
    if k in('ex','all'): return dg(d[3])
    if k=='and': return max(dg(d[3]),dg(d[4]))
    if k=='ind': return max(dg(d[4]),dg(d[5]),rk(d[1]))
    if k=='K': return max(dg(d[2]),dg(d[3]),rk(d[1]))
    return max(dg(d[1])-1,0)
def free(d):
    k=d[0]
    if k=='ax': return set().union(*[fv(t) for t in d[2:]])
    if k=='or': return fv(d[2])|fv(d[3])|free(d[4])
    if k=='and': return fv(d[1])|fv(d[2])|free(d[3])|free(d[4])
    if k=='ex': return fv(d[1])|fv(d[2])|free(d[3])
    if k=='all': return fv(d[1])|(free(d[3])-{d[2]})
    if k=='ind': return fv(d[1])|fv(d[3])|free(d[4])|(free(d[5])-{d[2]})
    if k=='K': return fv(d[1])|free(d[2])|free(d[3])
    return free(d[1])
def sb(a,m,d):
    k=d[0]; f=lambda x:sbF(a,m,x); g=lambda e:sb(a,m,e)
    if k=='ax': return d[:2]+tuple(f(t) for t in d[2:])
    if k=='or': return ('or',d[1],f(d[2]),f(d[3]),g(d[4]))
    if k=='and': return ('and',f(d[1]),f(d[2]),g(d[3]),g(d[4]))
    if k=='ex': return ('ex',f(d[1]),f(d[2]),g(d[3]))
    if k=='all': return ('all',f(d[1]),d[2],d[3] if d[2]==a else g(d[3]))
    if k=='ind': return ('ind',f(d[1]),d[2],f(d[3]),g(d[4]),d[5] if d[2]==a else g(d[5]))
    if k=='K': return ('K',f(d[1]),g(d[2]),g(d[3]))
    return ('R',g(d[1]))
def close(d):
    for a in sorted(free(d)): d=sb(a,0,d)
    return d
# rd d = (type, principal or cut formula, extra, children)
def principal(r): return None if r[0] in('Cut','Rep') else nf(r[1])
def rd(d):
    k=d[0]
    if k=='ax': return ('Ax',next(L for L in shape(*d[1:]) if true(L)),None,())
    if k=='or': return ('Or',('|',d[2],d[3]),d[1],(d[4],))
    if k=='and': return ('And',('&',d[1],d[2]),None,(d[3],d[4]))
    if k=='ex': return ('Ex',('E',d[1]),d[2],(d[3],))
    if k=='all': return ('All',('A',d[1]),d[2],(d[3],))
    if k=='ind':
        e=d[4]
        for m in range(val(d[3])): e=('K',inst(0,('c',m),d[1]),e,sb(d[2],m,d[5]))
        return ('Rep',None,None,(e,))
    if k=='R':
        r=rd(d[1])
        if r[0]=='Cut': return ('Rep',None,None,(('K',r[1],('R',r[3][0]),('R',r[3][1])),))
        return r[:3]+(tuple(('R',e) for e in r[3]),)
    C,d0,d1=d[1:]; r=rd(d0)
    if principal(r)!=nf(C): return r[:3]+(tuple(('K',C,e,d1) for e in r[3]),)
    if r[0]=='Ax': return ('Rep',None,None,(d1,))
    q=rd(d1)
    if principal(q)!=nf(neg(C)): return q[:3]+(tuple(('K',C,d0,e) for e in q[3]),)
    assert q[0]!='Ax'
    def pick(big,small):  # the instance of the All/And side that the Ex/Or side asks for, with its cut formula
        if big[0]=='All':
            m=val(small[2]); return inst(0,('c',m),big[1][1]),sb(big[2],m,big[3][0])
        return big[1][1+small[2]],big[3][small[2]]
    if r[0] in('All','And'):
        D,e=pick(r,q); return ('Cut',D,None,(('K',C,e,d1),('K',C,d0,q[3][0])))
    D,e=pick(q,r); return ('Cut',D,None,(('K',C,d0,e),('K',C,r[3][0],d1)))
def check(d):
    """the claim of the step lemma for one closed derivation; returns the children, closed"""
    ty,P,x,ch=rd(d); N=need(d)
    assert not any(false(X) for X in N),'false literal in need'
    assert all(fv(X)<=free(d) for X in N),'free variables of need'
    assert P is None or not fv(P),'principal closed'
    assert ty!='Ex' or closed(x),'witness closed'
    add={'Ax':[], 'Rep':[()], 'Or':[(P[1+x],)] if ty=='Or' else 0, 'And':[(P[1],),(P[2],)] if ty=='And' else 0,'Ex':[(inst(0,x,P[1]),)] if ty=='Ex' else 0,
         'All':[(inst(0,('f',x),P[1]),)] if ty=='All' else 0,'Cut':[(P,),(neg(P),)] if ty=='Cut' else 0}[ty]
    if ty not in('Cut','Rep'): assert nf(P) in N,'principal'
    if ty=='Ax': assert true(P)
    if ty=='Cut': assert rk(P)<dg(d) and not fv(P),'cut rank'
    for e,A in zip(ch,add):
        assert ok(e),'ok'; assert need(e)<=N|{nf(X) for X in A},'need'; assert o(e)<o(d),'ordinal'; assert dg(e)<=dg(d),'degree'
        assert free(e)<=({x} if ty=='All' else set()),'free'
    if not N and dg(d)==0: assert ty=='Rep'
    count[ty]=count.get(ty,0)+1
    return [close(sb(x,random.randrange(3),e)) if ty=='All' else e for e in ch]
# random derivations: any tree with the condition on eigenvariables derives what it needs
def rt(n,b=0):
    r=random.random()
    if n==0 or r<.35: return random.choice([Z,('f',random.randrange(3)),('c',random.randrange(3))]+[('b',i) for i in range(b)]*2)
    if r<.65: return S(rt(n-1,b))
    return (random.choice('+*'),rt(n-1,b),rt(n-1,b))
def rf(n,b=0):
    if n==0 or random.random()<.25: return (random.choice('=!'),rt(1,b),rt(1,b))
    k=random.choice('&|AE')
    return (k,rf(n-1,b),rf(n-1,b)) if k in '&|' else (k,rf(n-1,b+1))
fresh=[100]
def pf(A,n,flip):
    """a derivation that uses A: identity-like tree for A, not A"""
    k=A[0]
    if k=='=': return ('ax',0,A[1],A[2],Z,Z)
    if k=='!': return ('ax',0,A[1],A[2],Z,Z)
    B=neg(A)
    if k=='&': return ('and',A[1],A[2],('or',0,B[1],B[2],pf(A[1],n,flip)),('or',1,B[1],B[2],pf(A[2],n,flip)))
    if k=='A':
        fresh[0]+=1; a=fresh[0]; t=('f',a)
        return ('all',A[1],a,('ex',B[1],t,pf(inst(0,t,A[1]),n,flip)))
    return pf(B,n,flip)
def rdv(n):
    r=random.random()
    if n==0 or r<.08: return ('ax',random.randrange(12))+tuple(rt(1) for _ in range(4))
    if r<.2: return pf(rf(2),n,0)
    if r<.3: return ('or',random.randrange(2),rf(1),rf(1),rdv(n-1))
    if r<.38: return ('and',rf(1),rf(1),rdv(n-1),rdv(n-1))
    if r<.46: return ('ex',rf(1,1),rt(1),rdv(n-1))
    if r<.5:
        fresh[0]+=1; t=rt(1); e=('ax',1,Z,Z,Z,Z); return ('K',('=',t,t),('ax',1,Z,t,Z,Z),('ind',('!',t,t),fresh[0],rt(1),e,e))
    if r<.62:   # cut on a formula that both sides use
        C=rf(2); return ('K',C,pf(C,n,0),pf(C,n,0))
    if r<.78:
        d0=rdv(n-1); N=[X for X in need(d0)]
        C=random.choice(N) if N else rf(1); return ('K',C,d0,random.choice([rdv(n-1),pf(C,n,0)]))
    if r<.86:   # induction on any formula, any premises (the conclusion may be a false literal)
        fresh[0]+=1; return ('ind',rf(random.randrange(2),1),fresh[0],rt(1),rdv(n-1),rdv(n-1))
    if r<.93:   # induction with a step that is an instance of x=x -> Sx=Sx and the like
        fresh[0]+=1; a=fresh[0]; s=rt(0) if random.random()<.5 else Z; A=('=',('+',s,('b',0)),('+',s,('b',0))) if random.random()<.4 else ('=',('b',0),('b',0))
        if A[1]==('b',0): st=('ax',3,('f',a),('f',a),Z,Z); ba=('ax',1,Z,Z,Z,Z)
        else: st=('ax',1,Z,('+',s,S(('f',a))),Z,Z); ba=('ax',1,Z,('+',s,Z),Z,Z)
        return ('ind',A,a,rt(2),ba,st)
    if r<.97: fresh[0]+=1; return ('all',rf(1,1),fresh[0],rdv(n-1))   # other free variables below 'all'
    fresh[0]+=1; a=fresh[0]; A=('=',('b',0),('b',0)); return ('all',A,a,('ax',1,Z,('f',a),Z,Z))
def size(d): return 1+sum(size(x) for x in d if isinstance(x,tuple))
count={}; nodes=0; random.seed(int(sys.argv[1])); empty=0
for _ in range(int(sys.argv[2])):
    d=close(rdv(4))
    if not ok(d): continue
    for _ in range(dg(d)): d=('R',d)
    assert dg(d)==0
    todo=[d]; b=0
    while todo and b<200:
        e=todo.pop(random.randrange(len(todo)))
        if size(e)>20000: continue
        todo+=check(e); b+=1; nodes+=1
print('steps checked',nodes,count)
