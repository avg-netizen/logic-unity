# Two maps behind the lower bounds. 1: into the terms over c,g,h,f with exchange in h. 2: into the canonical codes, with labels.
import sys,os,random
sys.argv=sys.argv[:1]
exec(open('labels.py').read().split('L=sorted({a for a')[0])
random.seed(11)
C=('c',); g=lambda x:('g',x); f=lambda x,y,z:('f',x,y,z); h=lambda x,y:('h',x,y)
@memo
def lx(s,t):
    if s==C: return True
    if t==C: return False
    if any(lx(s,x) for x in t[1:]): return True
    return s[0]==t[0] and (all(lx(x,y) for x,y in zip(s[1:],t[1:])) or s[0]=='h' and lx(s[1],t[2]) and lx(s[2],t[1]))
def rt(n):
    if n<=1: return C
    s=random.choice('ghhf'); 
    if s=='g': return g(rt(n-1))
    k=2 if s=='h' else 3; return (s,)+tuple(rt(max(1,(n-1)//k+random.randint(-1,1))) for _ in range(k))
# structures over constants d_i, unary u_i, f: (i in a set of labels), ordered as terms
def test1(m,t0,G,N=300000):
    def im(s):
        if s[0]=='d': return h(m,h(G[s[1]],t0))
        if s[0]=='u': return h(G[s[1]],im(s[2]))
        return f(*map(im,s[1:]))
    def le(s,t):
        if t[0]=='d': return s[0]=='d' and lx(G[s[1]],G[t[1]])
        if any(le(s,x) for x in t[1:] if isinstance(x,tuple)): return True
        if s[0]!=t[0] : return False
        return lx(G[s[1]],G[t[1]]) and le(s[2],t[2]) if s[0]=='u' else all(le(x,y) for x,y in zip(s[1:],t[1:]))
    def rs(n):
        if n<=1: return ('d',random.randrange(len(G)))
        if random.random()<.6: return ('u',random.randrange(len(G)),rs(n-1))
        return ('f',)+tuple(rs(max(1,(n-1)//3+random.randint(-1,1))) for _ in range(3))
    S=[rs(random.randint(1,6)) for _ in range(1500)]; I=[im(s) for s in S]; p=b=0
    for _ in range(N):
        i,j=random.randrange(1500),random.randrange(1500)
        if lx(I[i],I[j]): p+=1; b+=not le(S[i],S[j])
    return len(G),p,b
R0=list({rt(random.randint(1,6)) for _ in range(500)})
for m in (h(g(C),f(C,C,C)),f(g(C),h(C,C),g(C))):
    t0=h(m,m); print('constants and unary labels in terms with exchange: labels, embedded, false',test1(m,t0,[r for r in R0 if not lx(m,r)][:60]),flush=True)
print('control, labels that may contain the mark',test1(g(C),h(g(C),g(C)),R0[:60]),flush=True)
# 2: c, g, f, h (sorted by value), k_a with label a: exponent w^(w^(a+1)) of the one term of a sum
def mk(P,Q,c): return M(P,Q,[a for a,e in c],digits(len(c),0,c))
A=[O,ONE,om(ONE),((),2,()),add(om(ONE),ONE),om(((),2,())),om(om(ONE)),add(om(ONE),om(ONE)),om(add(om(ONE),ONE))]
@memo
def J(t):
    if t==C: return M(S,S,[],[])
    if t[0]=='g': return R(J(t[1]))
    if t[0]=='f': return mk(J(t[1]),J(t[2]),[(J(t[3]),ONE)])
    if t[0]=='k': return mk(S,S,[(J(t[2]),om(om(add(A[t[1]],ONE))))])
    a,b=J(t[1]),J(t[2])
    if cmpE(ev(a,0),ev(b,0))<0: a,b=b,a
    return mk(S,S,[(a,O),(b,O)])
@memo
def lk(s,t):
    if s==C: return True
    if t==C: return False
    if any(lk(s,x) for x in t[1:] if isinstance(x,tuple)): return True
    if s[0]!=t[0]: return False
    if s[0]=='k': return ls(bt(A[s[1]]),bt(A[t[1]])) and lk(s[2],t[2])
    return all(lk(x,y) for x,y in zip(s[1:],t[1:])) or s[0]=='h' and lk(s[1],t[2]) and lk(s[2],t[1])
def rk(n):
    if n<=1: return C
    s=random.choice('ghfkkk')
    if s=='g': return g(rk(n-1))
    if s=='k': return ('k',random.randrange(len(A)),rk(n-1))
    k=2 if s=='h' else 3; return (s,)+tuple(rk(max(1,(n-1)//k+random.randint(-1,1))) for _ in range(k))
X=list({rk(random.randint(1,6)) for _ in range(1500)}); Y=[sh(J(t)) for t in X]
print('codes: terms',len(X),'canonical',sum(canon(J(t))==J(t) for t in X),flush=True)
p=b=0
for i in range(len(X)):
    for j in range(len(X)):
        if emb(Y[i],Y[j]): p+=1; b+=not lk(X[i],X[j])
print('codes: embedded, false',p,b)
