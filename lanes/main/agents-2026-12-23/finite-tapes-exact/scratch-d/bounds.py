"""Test of the two size bounds for `smgSent => flmArSent`, on programs that follow the Lean definitions clause by clause
(RoadWeakBaseGamUpLabVal: s1 s2 s3; GamUpLabMap: mA mB; GamUpLabSys: kap, cd, mm, Ty; GamUpBoxDef: Q, nx).
Numbers: 0; nodes (i,x,y) for nd i x y; lists ('c',b,X); names are tuples of boxes (j,p,q,r), places 0 or (name,); a box k is (1,p,L,0).
L1  sp(q1 t T)+sp(q2 t T) <= G(t) sp(T),  sl(Qt t X) <= G(t) sl(X);   G 0 = 2, G t = 40+2G(t1)+G(t2);  G t <= 2^(6 el t)
L3  el(Ft t X x) <= K el(x)          L4  el(cd b L) <= K^|L| (el(kap b)+2)
L5  ls(L/b) <= 2^(18 K^|L| wt b) ls(L), ls L = sl(Ty L)
N1  N(W/t) <= 2^(18 D(W) wt t) N(W),  D(W/t) <= K D(W),  D = largest K^|L| in W."""
import sys, random, math
sys.setrecursionlimit(100000); sys.dont_write_bytecode=True
K=int(sys.argv[1]) if len(sys.argv)>1 else 12
t1=lambda t: t[1] if t else 0
t2=lambda t: t[2] if t else 0
lb=lambda t: t[0] if t else 0
nd=lambda i,x,y:(i,x,y); cons=lambda b,X:('c',b,X)
pU=nd(1,0,0); pP=lambda X,Y:nd(2,X,Y); pW=lambda X:nd(3,X,0); pT=lambda A,C:nd(4,A,C); pL=nd(5,0,0); oL=cons(pU,0); o0=nd(0,0,0); bx=lambda X:pP(X,oL)
def Le(x,y):
    if x==0 and y==0: return True
    if y==0: return False
    return lb(y) in(3,4) and Le(x,t1(y)) or lb(y) in(2,3,4) and Le(x,t2(y)) or x!=0 and lb(x)==lb(y) and Le(t1(x),t1(y)) and Le(t2(x),t2(y))
def qq(t,b): return cons(q1(t,b),cons(q2(t,b),0))
def q1(t,T):
    if t==0 or T==0 or lb(T)==1: return 0
    if lb(T)==2: return pP(Qt(t1(t),t1(T)),t2(T))
    if lb(T)==3: return pW(Qt(t1(t),t1(T)))
    if lb(T)==4:
        if lb(t)==0: return pT(t1(T),Qt(t1(t),t2(T)))
        if lb(t)==2: return pT(Qt(t1(t),t1(T)),cons(pP(t1(T),qq(t2(t),T)),t2(T)))
        return pP(cons(pW(cons(bx(t1(T)),cons(bx(qq(t1(t),T)),cons(bx(qq(t2(t),T)),0)))),0),t2(T))
    return pT(cons(bx(qq(t1(t),T)),cons(bx(qq(t2(t),T)),0)),oL)
def q2(t,T):
    if t==0: return 0
    if lb(T)==2: return pP(t1(T),Qt(t2(t),t2(T)))
    if lb(T)==3: return pP(cons(pW(Qt(t1(t),t1(T))),0),cons(pP(t1(T),qq(t2(t),T)),0))
    return 0
def Qt(t,X):
    if t==0 or X==0: return 0
    if lb(t)==0: return cons(q1(t1(t),X[1]),cons(q2(t1(t),X[1]),X[2]))
    return cons(X[1],Qt(t1(t),X[2]))
cf0=lambda l,r:nd(0,nd(2,l,t1(r)),0)
cf1=lambda l,r:nd(1,nd(0,nd(0,nd(0,nd(2,l,t1(t1(t1(t1(r))))),0),t2(t1(t1(r)))),0),0)
cw=lambda l,r:nd(0,nd(0,nd(0,nd(2,l,t1(t1(t1(r)))),0),t2(t1(r))),0)
l1=lambda b:nd(0,nd(0,b,o0),0)
l2=lambda r:nd(1,nd(0,nd(0,r,o0),0),0)
l3=lambda r:nd(1,nd(1,nd(0,nd(0,r,o0),0),0),0)
BAD=[0]
def fp(t,T,x):
    if t==0: BAD[0]+=1; return 0
    f,F=fp,Ft; u,w,a,b=t1(t),t2(t),t1(x),t2(x)
    if lb(T)==2: return nd(1,nd(0,nd(0,a,F(w,t2(T),b)),0),0) if Le(u,a) else nd(0,nd(0,F(u,t1(T),a),b),0)
    if lb(T)==3:
        if x==0: return nd(0,0,0)
        if Le(u,a): return nd(1,nd(0,nd(0,o0,nd(0,nd(0,a,f(w,T,b)),0)),0),0)
        r=f(t,T,b); return (cf0 if lb(r)==0 else cf1)(F(u,t1(T),a),r)
    if lb(T)==4:
        if lb(t)==0:
            if lb(x)==2: return nd(0,nd(2,a,t1(f(t,T,b))),0)
            if lb(x)==3: return nd(0,nd(3,t1(f(t,T,a)),t1(f(t,T,b))),0)
            return nd(0,nd(0,F(u,t2(T),a),0),0)
        if lb(t)==2:
            if lb(x)==2: return nd(0,nd(2,F(u,t1(T),a),t1(f(t,T,b))),0) if Le(w,b) else nd(0,nd(0,nd(0,nd(0,a,f(w,T,b)),0),0),0)
            if lb(x)==3: return nd(0,nd(3,t1(f(t,T,a)),t1(f(t,T,b))),0)
            return nd(0,nd(0,nd(1,a,0),0),0)
        if lb(x)==2: return cw(l1(a),f(t,T,b))
        if lb(x)==3: return cw(l3(f(w,T,b)),f(t,T,a)) if Le(u,a) else cw(l2(f(u,T,a)),f(t,T,b))
        return nd(0,nd(0,o0,a),0)
    if x==0: return nd(0,nd(0,o0,0),0)
    if lb(x)==lb(t): return nd(0,nd(2,l2(f(w,T,b)),t1(f(t,T,a))),0) if Le(u,a) else nd(0,nd(2,l1(f(u,T,a)),t1(f(t,T,b))),0)
    return nd(0,nd(3,t1(f(t,T,a)),t1(f(t,T,b))),0)
def Ft(t,X,x):
    if t==0: BAD[0]+=1; return 0
    if lb(t)==0: return fp(t1(t),X[1],t1(x)) if lb(x)==0 else nd(1,x,0)
    return x if lb(x)==0 else nd(1,Ft(t1(t),X[2],t1(x)),0)
el=lambda t: 1 if t==0 else 1+el(t[1])+el(t[2])
G=lambda t: 2 if t==0 else 40+2*G(t[1])+G(t[2])
def sl(X):
    n=1
    while X: n+=1+sp(X[1]); X=X[2]
    return n
sp=lambda T:1 if T==0 else 1+sl(T[1])+sl(T[2])
# labels and terms: 'c', ('h',x,y), ('k',x,b), ('g',x), ('f',x,y,z)
kap=lambda b:0 if b=='c' else nd(3 if b[0]=='h' else 4,kap(b[1]),kap(b[2]))
wt=lambda t:1 if t=='c' else {'g':3,'h':2,'k':2,'f':1}[t[0]]+sum(map(wt,t[1:]))
Ty=lambda L: cons(pL,0) if L==() else L[0][1]          # L = ((e, Ty of the new list), older...)
def cd(b,L): return nd(0,kap(b),0) if L==() else Ft(L[0][0],Ty(L[1:]),cd(b,L[1:]))
def mem(b,L): return L==() or mem(b,L[1:]) and not Le(L[0][0],cd(b,L[1:]))
SM={}
def ls(L):
    k=id(L)
    if k not in SM: SM[k]=(sl(Ty(L)),L)
    return SM[k][0]
def quo(b,L): e=cd(b,L); return ((e,Qt(e,Ty(L))),)+L
S={'n':0,'L1':0,'L2':0,'L3':0,'L4':0,'L5':0,'N':0,'N1':0,'N2':0}; R={}
def top(k,v): R[k]=max(R.get(k,0),v)
def chk(k,a): S[k]+=not a
def lab_step(b,L):
    e=cd(b,L); X=Ty(L); L2=quo(b,L); S['n']+=1
    chk('L1',sl(Ty(L2))<=G(e)*sl(X)); top('sl ratio / G',sl(Ty(L2))/(G(e)*sl(X)))
    chk('L2',math.log2(G(e))<=6*el(e)); d=K**len(L)
    chk('L4',el(e)<=d*(el(kap(b))+2)); chk('L5',math.log2(sl(Ty(L2))/sl(X))<=18*d*wt(b)); top('log ratio / (d wt)',math.log2(sl(Ty(L2))/sl(X))/(d*wt(b)))
    return L2
def rlab(r,d): return 'c' if d==0 or r.random()<.2 else (r.choice('hk'),rlab(r,d-1),rlab(r,d-1))
def rt(r,d):
    if d==0 or r.random()<.15: return 'c'
    s=r.choice('ghkkf')
    if s=='g': return ('g',rt(r,d-1))
    if s=='h': return ('h',rt(r,d-1),rt(r,d-1))
    if s=='k': return ('k',rt(r,d-1),rlab(r,2))
    return ('f',rt(r,d-1),rt(r,d-1),rt(r,d-1))
def labs(rounds,seed,steps):
    for q in range(rounds):
        r=random.Random(seed+q); P=list({rlab(r,3) for _ in range(60)}); L=()
        for _ in range(steps):
            P=[b for b in P if mem(b,L)]; c=[b for b in P if b!='c']
            if not c: break
            b=r.choice(c); e=cd(b,L); X=Ty(L)
            for a in P:
                x=cd(a,L)
                if not Le(e,x): y=Ft(e,X,x); chk('L3',el(y)<=K*el(x)); top('el ratio',el(y)/el(x))
            L=lab_step(b,L)
            if ls(L)>60000: break
# names
en=(((4,((),),((),),((),)),),)      # the place that holds {c}
TOP=((4,((),),((),),((),)),(3,en,en,0),(0,0,0,en),(2,0,0,0),(1,0,(),0))
CL={'k':1,'g':3,'h':0,'f':2}
def args(t): return {'g':lambda:('c','c',t[1]),'h':lambda:(t[1],t[2],'c'),'f':lambda:t[1:]}[t[0]]()
pl=lambda W,p: W if p==0 else p[0]
def Q(t,W,memo):
    """None if t is not in S(W)"""
    if t=='c': return () if TOP[0] in W else None
    k=(id(t),id(W))
    if k in memo: return memo[k][0]
    out=None
    for i,b in enumerate(W):
        if b[0]!=CL[t[0]]: continue
        if t[0]=='k':
            q=Q(t[1],pl(W,b[1]),memo)
            if q is None or not mem(t[2],b[2]): continue
            new=((1,b[1],lab_step(t[2],b[2]),0),(1,(q,),b[2],0))
        else:
            x=args(t); q=[Q(x[j],pl(W,b[j+1]),memo) for j in range(3)]
            if None in q: continue
            u=[b[:j+1]+((q[j],),)+b[j+2:] for j in range(3)]
            new={'g':(u[2],),'h':(u[0],u[1]),'f':tuple(u)}[t[0]]
        out=W[:i]+new+W[i+1:]; break
    memo[k]=(out,t,W); return out
def N(W,m):
    k=id(W)
    if k not in m: m[k]=(1+sum(2+pn(b[1],m)+(ls(b[2]) if b[0]==1 else pn(b[2],m)+pn(b[3],m)) for b in W),W)
    return m[k][0]
pn=lambda p,m:1 if p==0 else N(p[0],m)
def D(W,m):
    k=id(W)
    if k not in m: m[k]=(max([1]+[max(dn(b[1],m),K**len(b[2]) if b[0]==1 else max(dn(b[2],m),dn(b[3],m))) for b in W]),W)
    return m[k][0]
dn=lambda p,m:1 if p==0 else D(p[0],m)
def names(rounds,seed,steps,cap):
    big=0; dm=0
    for q in range(rounds):
        r=random.Random(seed+q); P=[t for t in {rt(r,3) for _ in range(60)} if wt(t)<26]; W=TOP
        for _ in range(steps):
            memo={}; P=[t for t in P if Q(t,W,memo) is not None]; c=[t for t in P if t!='c']
            if not c: break
            t=r.choice(c); Z=Q(t,W,memo); a,b=N(W,{}),N(Z,{}); d,d2=D(W,{}),D(Z,{}); S['N']+=1
            chk('N1',math.log2(b/a)<=18*d*wt(t)); chk('N2',d2<=K*d); top('names: log ratio / wt',math.log2(b/a)/wt(t)); top('names: ratio/wt',b/a/wt(t)); dm=max(dm,d2); W=Z; big=max(big,b)
            if b>cap: break
    R['largest N']=big; R['largest D']=dm
if __name__=='__main__':
    labs(300,1,5); print('labels',S,R,flush=True); names(300,1,7,20000); print('names',S,{k:round(v,3) for k,v in R.items()},'junk calls',BAD[0])
