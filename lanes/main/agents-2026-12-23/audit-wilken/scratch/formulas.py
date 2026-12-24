import sys,random; sys.path.insert(0,'.')
from small import *
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
O1=Om(1)
def powO(n): return ONE if n==0 else exp(S(*[Om(1)]*n))
def phi(cs,i):      # finite Veblen function phi(c_n,...,c_1,i), cs=[c_n,...,c_1]; None if not in normal form
    D=Z; n=len(cs)
    for j,c in enumerate(cs):
        D=add(D,mul(powO(n-j),c))
    if not D: return None
    a=th(add(D,i))
    return a,D
base=[Z,ONE,nat(2),nat(3),W,add(W,ONE),mul(W,nat(2)),exp(nat(2)),exp(W),exp(add(W,ONE)),e0,add(e0,ONE),add(e0,W),mulp(e0,W),e1,ew,ew1,ew2,f20,add(f20,f20),fw0,fe,G0,add(G0,ONE)]
def powa(a,n): return ONE if n==0 else exp(S(*[a]*n))
def wl(x): return wall(x)
def logl(x): return logend(x)
bad=0; n1=0; ex=0; pool=list(base); three=0; lim=0; shifted=0; agree=0
for trial in range(3000):
    if trial%250==0: print("trial",trial,"tested",n1,"bad",bad,"differ",ex,flush=True)
    n=random.randint(2,5)
    cs=[random.choice(pool) if random.random()<.6 else Z for _ in range(n)]
    if cs[0]==Z: cs[0]=random.choice(pool[1:6])
    i=random.choice(pool) if random.random()<.6 else Z
    a,D=phi(cs,i)
    if not (all(lt(c,a) for c in cs) and lt(i,a)): continue
    if not lt(a,SVO:=th(((1,mulp(O1,W)),))): continue
    if issup(ONE,D,i): shifted+=1; i_v=i  # the enumeration index moves by one here
    n1+=1
    de=cs[-1]; pre=cs[:-1]            # pre[j] has degree len(pre)-j
    nz=[(len(pre)-j,c) for j,c in enumerate(pre) if c!=Z]
    if not nz: n1-=1; continue
    three+=len(cs)>=3; lim+=(de!=Z and finpart(de)[1]==0)
    d,c0=nz[-1]
    # D's formulas
    dp_=add(ONE,de) if logl(c0)==Z else de
    A=S(*[mul(powa(a,m),c) for m,c in nz])
    e=add(A,dp_)
    if mu(a)!=exp(e): bad+=1; print('MU',sh(a),sh(mu(a)),sh(exp(e)))
    r=logl(c0) if de==Z else logl(de)
    li=Z if issup(ONE,D,i) else logl(i)
    W1=S(nu((a,),mu(a)),mul(a,S(A,nat(d),de)),wl(r),wl(li))
    if W1!=wall(a):
        bad+=1
        if bad<8: print('WALL',[sh(c) for c in cs],sh(i),'\n   prog',sh(wall(a)),'\n   D   ',sh(W1))
    # printed = repaired
    if wall(a,mts)!=wall(a) or nu((a,),mu(a),mts)!=nu((a,),mu(a)): ex+=1
    if len(pool)<60 and random.random()<.1 and len(str(a))<600: pool.append(a); pool.append(mu(a)) if lt(mu(a),SVO) else None
print('lists tested',n1,'with >=3 coordinates',three,'limit last coordinate',lim,'shifted enumeration',shifted,'| formula failures',bad,'| printed != repaired',ex)
