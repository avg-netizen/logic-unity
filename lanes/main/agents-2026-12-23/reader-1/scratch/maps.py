"""Second test of the two maps of kruskal-case/PLAN.md, written from the Lean definitions
(PointerCoverEliminate.process/read, PointerCoverScript.select, ts of RcoTree). Also tests the TREE FORMULAS of the plan."""
import random
from functools import lru_cache
# scripts
NIL=('nil',)
def live(s): return s[0]=='say' or (s[0]=='seq' and (live(s[1]) or live(s[2]))) or (s[0]=='loop' and live(s[1]))
def select(i,b,s):
    if s[0]=='nil': return NIL
    if s[0]=='say': return s if (s[1]==i)==b else NIL
    if s[0]=='seq': return ('seq',select(i,b,s[1]),select(i,b,s[2]))
    return ('loop',select(i,b,s[1]),s[2])
def process(i,x,t):
    if t[0]=='nil': return x
    if t[0]=='say': return ('loop',x,('say',0)) if t[1]==i else ('seq',x,t)
    if t[0]=='seq': return process(i,process(i,x,t[1]),t[2])
    s,a=t[1],t[2]
    if not live(a): return process(i,x,s)
    b,c=select(i,True,s),select(i,False,s)
    return ('loop',('seq',x,c),('loop',b,a)) if live(b) else ('seq',x,('loop',c,a))
def read(i,w): return NIL if not w else process(i,('say',w[0]),read(i+1,w[1:]))
def at(n): return ('a',n)
def b(j,x,y,z): return ('b',j,x,y,z)
def sA(X,s):
    if s[0]=='nil': return at(0)
    if s[0]=='say': return X[s[1]] if s[1]<len(X) else at(1)
    if s[0]=='seq': return b(0,sA(X,s[1]),sA(X,s[2]),at(0))
    return b(1,sA(X,s[1]),sA([],s[2]),at(0)) if live(s[1]) else at(0)
SEED=('seed',)
def ts(p):
    if p[0]=='seed': return at(2)
    if p[0]=='rai':
        t=ts(p[1]); return t if t==at(2) else b(3,at(0),at(0),t)
    _,q,r,K,w=p
    assert all(l<len(K)+i for i,l in enumerate(w))
    return b(2,ts(q),ts(r),sA([ts(x) for x in K],read(len(K),list(w))))
@lru_cache(None)
def emb(s,t):
    if t[0]=='a': return s==t
    return any(emb(s,x) for x in t[2:]) or (s[0]=='b' and s[1]==t[1] and all(map(emb,s[2:],t[2:])))
# terms ('c',) ('g',x) ('h',x,y) ('k',x,e) ('f',x,y,z), general embedding
@lru_cache(None)
def te(s,t): return any(te(s,x) for x in t[1:]) or (s[0]==t[0] and all(map(te,s[1:],t[1:])))
C=('c',)
def B(e,l,i):
    if e==C: return [l,i]
    X=B(e[1],l,i); return X+B(e[2],l,i+len(X))+[i] if e[0]=='h' else X+B(e[2],i,i+len(X))
def mv(p,q,K,w): return ('mov',p,q,K,w)
def gam(t):
    o=t[0]
    if o=='c': return mv(SEED,SEED,[SEED],[0])
    if o=='f': return mv(gam(t[1]),gam(t[2]),[gam(t[3])],[0])
    if o=='g': return ('rai',gam(t[1]))
    if o=='h': return mv(SEED,SEED,[gam(t[1]),gam(t[2])],[0,1])
    return mv(SEED,SEED,[gam(t[1])],[0]+B(t[2],1,2))
G=lru_cache(None)(lambda t: ts(gam(t)))
def nils(t): return t==at(0) or (t[0]=='b' and t[1]==0 and all(map(nils,t[2:])))
def is0(t,L): # t = b0(L,J,0), J nils
    return t[0]=='b' and t[1]==0 and L(t[2]) and nils(t[3]) and t[4]==at(0)
def isT(t,e): # t = tau e
    if not(t[0]=='b' and t[1]==1 and t[4]==at(0)): return False
    if e==C: return t[2]==at(1) and t[3]==at(1)
    if e[0]=='h': return t[2][0]=='b' and t[2][1]==0 and isT(t[2][2],e[1]) and isT(t[2][3],e[2]) and t[2][4]==at(0) and t[3]==at(1)
    return is0(t[2],lambda u:isT(u,e[1])) and isT(t[3],e[2])
def formula(t):
    o=t[0]; T=G(t); s=at(2)
    if o=='c': return T==b(2,s,s,s)
    if o=='f': return T==b(2,G(t[1]),G(t[2]),G(t[3]))
    if o=='g': return T==b(3,at(0),at(0),G(t[1]))
    if o=='h': return T==b(2,s,s,b(0,G(t[1]),G(t[2]),at(0)))
    z=T[4]; return T[:4]==('b',2,s,s) and z[0]=='b' and z[1]==1 and is0(z[2],lambda u:u==G(t[1])) and isT(z[3],t[2]) and z[4]==at(0)
def kap(e):
    if e==at(1): return ('k',C,C)
    if e==at(0): return ('h',C,C)
    assert e[1] in(0,1) and e[4]==at(0); return (('h','k')[e[1]],kap(e[2]),kap(e[3]))
def dlt(t):
    if t==at(2): return ('f',C,C,C)
    if t==at(0): return ('g',C)
    _,j,x,y,z=t
    if j==3: return ('g',dlt(z))
    if j==2: return ('f',dlt(x),dlt(y),dlt(z))
    assert z==at(0); return ('h',dlt(x),dlt(y)) if j==0 else ('k',dlt(x),kap(y))
def rt(n,ex=False):
    if n<=1: return C
    o=random.choice('hk' if ex else 'gghhkkkf')
    if o=='g': return ('g',rt(n-1))
    if o=='f':
        a,d=random.randint(0,n//2),random.randint(0,n//2); return ('f',rt(a),rt(d),rt(n-1-a-d))
    a=random.randint(0,n-1); return (o,rt(a,ex),rt(n-1-a,ex or o=='k'))
def rs(n):
    if n<=1 or random.random()<.15: return SEED
    if random.random()<.25: return ('rai',rs(n-1))
    d=random.randint(0,3); K=[rs(n//(d+1)) for _ in range(d)]
    return mv(rs(n//3),rs(n//3),K,[random.randrange(d+i) for i in range(random.randint(0,7))] if d else [])
random.seed(20261224)
T=list({rt(random.randint(1,16)) for _ in range(4000)}); print('terms',len(T),'tree formulas fail',sum(not formula(t) for t in T))
def run(name,L,m,f,n):
    pos=bad=0
    for _ in range(n):
        u,v=random.choice(L),random.choice(L)
        if emb(f(u),f(v)) if m=='g' else te(f(u),f(v)):
            pos+=1; bad+= not (te(u,v) if m=='g' else emb(u,v))
    print(name,'pairs',n,'embedded',pos,'false',bad)
run('gamma',T,'g',G,400000)
S=list({ts(rs(random.randint(1,16))) for _ in range(8000)}); D={t:dlt(t) for t in S}; print('source trees',len(S))
run('delta',S,'d',D.get,400000)
# the constant c must not go to the seed
s=at(2); print('c to seed: false embedding of f(c,c,c) in h(c,c):',emb(b(2,s,s,s),b(2,s,s,b(0,s,s,at(0)))),te(('f',C,C,C),('h',C,C)))
