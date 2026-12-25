# Map of trees of canonical sources into terms over c,g,h,f,k where the second place of k has only c and h. Does an embedding of the terms give one of the trees?
import sys, random
sys.path.insert(0,'../../paper-read/scratch'); sys.dont_write_bytecode=True
from defs import *
seed=int(sys.argv[1]) if len(sys.argv)>1 else 1; random.seed(seed)
C=('c',)
def dead(t): return t==A[0] or t[0]=='b' and t[1]==0 and t[4]==A[0] and dead(t[2]) and dead(t[3])
@memo
def lab(t):                      # exponent tree: a1 -> c, b1(P,E) -> h(P,E), dead parts of a b0 are left out
    if t==A[1]: return C
    assert t[0]=='b' and t[1] in (0,1) and t[4]==A[0],t
    if t[1]==0:
        assert dead(t[3]) and not dead(t[2]),t
        return lab(t[2])
    return ('h',lab(t[2]),lab(t[3]))
def mkmap(z,s):
    @memo
    def F(t):
        if t==A[2]: return s
        if t==A[0]: return z
        if t[1]==3: return ('g',F(t[4]))
        if t[1]==2: return ('f',F(t[2]),F(t[3]),F(t[4]))
        if t[1]==0: return ('h',F(t[2]),F(t[3]))
        return ('k',F(t[2]),lab(t[3]))
    return F
F=mkmap(('h',C,C),('g',C))
@memo
def le(s,t):
    if s==C: return True
    if t==C: return False
    return any(le(s,x) for x in t[1:]) or s[0]==t[0] and all(le(x,y) for x,y in zip(s[1:],t[1:]))
W=om(ONE); TWO=((),2,())
def rn(d):
    a=O
    for _ in range(random.randint(0,2)): a=add(om(rn(d-1)) if d>0 else ONE,a) if random.random()<.5 else add(a,om(rn(d-1)) if d>0 else ONE)
    return a
def src(n):
    if n<=1 or random.random()<.12: return S
    if random.random()<.2: return R(src(n-1))
    m=random.choice([0,1,1,2,2,3]); return M(src(n//3) if random.random()<.6 else S,src(n//3) if random.random()<.6 else S,[src(max(1,(n-1)//max(m,1))) for _ in range(m)],digits(m,0,[(None,rn(random.randint(0,2))) for _ in range(m)]))
def sz(t): return 1 if t[0]=='a' else 1+sum(map(sz,t[2:]))
T=set()
for _ in range(9000):
    t=sh(canon(src(random.randint(1,14))))
    if sz(t)<=60: T.add(t)
T=sorted(T,key=sz)
print('trees of canonical sources',len(T),'largest',sz(T[-1]))
def test(F,L,N=None):
    pos=bad=0; ex=None
    it=((s,t) for s in L for t in L) if N is None else ((random.choice(L[:len(L)//3]),random.choice(L)) for _ in range(N))
    for s,t in it:
        if le(F(s),F(t)):
            pos+=1
            if not emb(s,t):
                bad+=1
                if ex is None: ex=(s,t)
    return pos,bad,ex
print('all pairs of the 1200 smallest: embedded, false, example',test(F,T[:1200]))
print('random pairs',test(F,T,600000))
LS=sorted({AX([],read(1,(0,)+tg(1,pw(om(rn(3))))))[3] for _ in range(4000)},key=sz)[:900]
p=b=0
for s in LS:
    for t in LS:
        if le(lab(s),lab(t)): p+=1; b+=not emb(s,t)
print('labels',len(LS),'embedded',p,'false',b)
print('control, empty sum to c:',test(mkmap(C,('g',C)),T[:600])[:2])
print('control, seed to c:',test(mkmap(('h',C,C),C),T[:600])[:2])
print('control, empty sum = seed:',test(mkmap(('g',C),('g',C)),T[:600])[:2])
