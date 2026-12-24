# proto-env.py: the reduction as in GtzRed: a closed tree is a derivation with an assignment; ch(m,T) takes the number m as an argument. Few variables, so that they collide. (a computation)
import sys,random
src=open('proto.py').read(); exec(src[:src.index("count={}; nodes=0")])
class Few(list):          # eigenvariables from a small set
    def __getitem__(s,i): return s.v
    def __setitem__(s,i,x): s.v=random.randrange(4)
fresh=Few(); fresh.v=0
def need(d):              # syntactic end sequent, as in GtzDrv
    k=d[0]; r=lambda N,*Xs:N-set(Xs)
    if k=='ax': return frozenset(shape(*d[1:]))
    if k=='or': return frozenset({('|',d[2],d[3])})|r(need(d[4]),d[2+d[1]])
    if k=='and': return frozenset({('&',d[1],d[2])})|r(need(d[3]),d[1])|r(need(d[4]),d[2])
    if k=='ex': return frozenset({('E',d[1])})|r(need(d[3]),inst(0,d[2],d[1]))
    if k=='all': return frozenset({('A',d[1])})|r(need(d[3]),inst(0,('f',d[2]),d[1]))
    if k=='ind': return frozenset({inst(0,d[3],d[1])})|r(need(d[4]),inst(0,Z,d[1]))|r(need(d[5]),neg(inst(0,('f',d[2]),d[1])),inst(0,S(('f',d[2])),d[1]))
    return r(need(d[2]),d[1])|r(need(d[3]),neg(d[1]))
def lc(x,k=0):            # no loose bound variable
    if x[0]=='b': return x[1]<k
    if x[0] in 'cf': return True
    return all(lc(y,k+(x[0] in 'AE')) for y in x[1:])
def der(d):
    k=d[0]
    if k=='ax': return all(lc(t) for t in d[2:])
    if k=='or': return lc(d[2]) and lc(d[3]) and der(d[4])
    if k=='and': return lc(d[1]) and lc(d[2]) and der(d[3]) and der(d[4])
    if k=='ex': return lc(d[1],1) and lc(d[2]) and der(d[3])
    if k=='all': return lc(d[1],1) and der(d[3]) and d[2] not in fv(d[1]) and all(d[2] not in fv(X) for X in need(d[3])-{inst(0,('f',d[2]),d[1])})
    if k=='ind': return lc(d[1],1) and lc(d[3]) and der(d[4]) and der(d[5]) and d[2] not in fv(d[1]) and all(d[2] not in fv(X) for X in need(d[5])-{neg(inst(0,('f',d[2]),d[1])),inst(0,S(('f',d[2])),d[1])})
    return lc(d[1]) and der(d[2]) and der(d[3])
def ev(p,x):
    if x[0]=='f': return ('c',dict(p).get(x[1],0))
    if x[0] in 'cb': return x
    return nf((x[0],)+tuple(ev(p,y) for y in x[1:]))
def upd(p,a,m): return tuple(sorted({**dict(p),a:m}.items()))
def InS(T):
    if T[0]=='sL': return frozenset(X for X in (ev(T[2],Y) for Y in need(T[1])) if not false(X))
    if T[0]=='sR': return InS(T[1])
    return (InS(T[2])-{T[1]})|(InS(T[3])-{neg(T[1])})
def dO(d):
    k=d[0]
    if k=='ax': return ONE
    if k=='or': return nsum(dO(d[4]),ONE)
    if k in('ex','all'): return nsum(dO(d[3]),ONE)
    if k=='and': return nsum(nsum(dO(d[3]),dO(d[4])),ONE)
    if k=='ind': return (nsum(dO(d[4]),dO(d[5])),)
    return nsum(nsum(dO(d[2]),dO(d[3])),ONE)
def tO(T): return dO(T[1]) if T[0]=='sL' else (tO(T[1]),) if T[0]=='sR' else nsum(tO(T[2]),tO(T[3]))
def tg(T): return dg(T[1]) if T[0]=='sL' else max(tg(T[1])-1,0) if T[0]=='sR' else max(tg(T[2]),tg(T[3]),rk(T[1]))
def Sub(P,n): return P[1+min(n,1)] if P[0] in '&|' else nf(inst(0,('c',n),P[1]))
def hdr(T):
    if T[0]=='sL':
        d,p=T[1:]; k=d[0]
        if k=='ax': return (0,next(X for X in (ev(p,Y) for Y in shape(*d[1:])) if true(X)),0)
        if k=='or': return (2,ev(p,('|',d[2],d[3])),d[1])
        if k=='and': return (1,ev(p,('&',d[1],d[2])),0)
        if k=='ex': return (2,ev(p,('E',d[1])),ev(p,d[2])[1])
        if k=='all': return (1,ev(p,('A',d[1])),0)
        return (3,0,0)
    if T[0]=='sR':
        h=hdr(T[1]); return (3,0,0) if h[0]==4 else h
    C,h,g=T[1],hdr(T[2]),hdr(T[3])
    if not(h[0]<3 and h[1]==C): return h
    if h[0]==0: return (3,0,0)
    if not(g[0]<3 and g[1]==neg(C)): return g
    return (4,Sub(C,h[2] if h[0]==2 else g[2]),0)
WRONG=len(sys.argv)>3     # the trap: a := n at every leaf
def allupd(T,a,m): return ('sL',T[1],upd(T[2],a,m)) if T[0]=='sL' else ('sR',allupd(T[1],a,m)) if T[0]=='sR' else ('sK',T[1],allupd(T[2],a,m),allupd(T[3],a,m))
def eig(T):
    h=hdr(T)
    if h[0]!=1 or h[1][0]!='A': return None
    if T[0]=='sL': return T[1][2]
    if T[0]=='sR': return eig(T[1])
    g=hdr(T[2]); return eig(T[2]) if not(g[0]<3 and g[1]==T[1]) else eig(T[3])
def ch(m,T):
    if WRONG and eig(T) is not None: return allupd(ch0(m,T),eig(T),m)
    return ch0(m,T)
def ch0(m,T):
    if T[0]=='sL':
        d,p=T[1:]; k=d[0]
        if k=='or': return ('sL',d[4],p)
        if k=='and': return ('sL',d[3+min(m,1)],p)
        if k=='ex': return ('sL',d[3],p)
        if k=='all': return ('sL',d[3],upd(p,d[2],m))
        if k=='ind':
            e=('sL',d[4],p)
            for i in range(ev(p,d[3])[1]): e=('sK',Sub(('A',ev(p,d[1])),i),e,('sL',d[5],upd(p,d[2],i)))
            return e
        return ('sK',ev(p,d[1]),('sL',d[2],p),('sL',d[3],p))
    if T[0]=='sR':
        h=hdr(T[1]); return ('sK',h[1],('sR',ch(0,T[1])),('sR',ch(1,T[1]))) if h[0]==4 else ('sR',ch(m,T[1]))
    C,U,V=T[1:]; h,g=hdr(U),hdr(V)
    if not(h[0]<3 and h[1]==C): return ('sK',C,ch(m,U),V)
    if h[0]==0: return V
    if not(g[0]<3 and g[1]==neg(C)): return ('sK',C,U,ch(m,V))
    w=h[2] if h[0]==2 else g[2]
    return ('sK',C,ch(w,U),V) if m==0 else ('sK',C,U,ch(w,V))
def leaves(T): return [T] if T[0]=='sL' else leaves(T[1]) if T[0]=='sR' else leaves(T[2])+leaves(T[3])
cnt={}; steps=coll=0; random.seed(int(sys.argv[1]))
for _ in range(int(sys.argv[2])):
    d=rdv(4)
    if not der(d): continue
    T=('sL',d,tuple((a,random.randrange(3)) for a in range(3)))
    for _ in range(random.randrange(dg(d)+1)): T=('sR',T)
    todo=[T]; b=0
    while todo and b<150:
        T=todo.pop(random.randrange(len(todo)))
        if size(T)>20000: continue
        N=InS(T); h=hdr(T); k,P,w=h; b+=1; steps+=1; cnt[k]=cnt.get(k,0)+1
        assert not any(false(X) for X in N)
        if k==0: assert true(P) and P in N; continue
        if k<3: assert P in N and P[0] in ('&A' if k==1 else '|E')
        if k==4: assert rk(P)<tg(T),'cut rank'
        c=eig(T)
        if c is not None and len({dict(l[2]).get(c) for l in leaves(T)})>1: coll+=1
        for m in ([0,1] if k==4 or k==1 else [0])+([random.randrange(4)] if k==1 else []):
            e=ch(m,T); add={1:lambda:{Sub(P,m)},2:lambda:{Sub(P,w)},3:lambda:set(),4:lambda:{P if m==0 else neg(P)}}[k]()
            assert InS(e)<=N|add,'end sequent'; assert tO(e)<tO(T),'ordinal'; assert tg(e)<=tg(T),'rank'
            todo.append(e)
print('steps',steps,'by kind',dict(sorted(cnt.items())),'; ∀-steps whose variable has several values in the tree:',coll)
