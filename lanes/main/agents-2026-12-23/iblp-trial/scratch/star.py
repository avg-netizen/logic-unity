"""star.py seed seconds cap [start]: the covering with condition (G) in place of (Top).
(G) every medium tape row r with step>=2 has an X-row R* in its block (phi(r)<=R*<phi(r+1)): medium; first point and all pairs (x,y), y<r, of r go to pairs of R*; (phi(p(r)),phi(r)) is a pair of R*;
    lim(R*)=phi(lim(r)); phi(r) is on the way of R*.
When T completes r, its new rows get partners in the family of R*.  (G+) p(R*) < phi(s_1).  Counted: how often R* is not phi(r), and the two cases of a completion in T."""
import time; from inv import *; import inv; from sep import AA,kind
cnt=collections.Counter(); ex={}
def ptype(l,a): return 'short' if len(a)<2*l else 'medium' if len(a)==2*l else 'long'
def star(P,r):
    a,l=AA(P.t,r); k=len(a)-l; ph=P.phi; best=None
    for R in range(ph(r),P.pi[r]+1):
        L,A=P.X[R-1][:2]
        if ptype(L,A)!='medium' or A[0]!=ph(a[0]) or A[-L]!=ph(a[-l]): continue
        F={A[i]:A[i+L] for i in range(len(A)-L)}
        if any(F.get(ph(a[i]))!=ph(a[i+l]) for i in range(k)): continue      # last pair: phi(r) itself
        x=R
        while x>ph(r): x=P.X[x-1][1][-2]
        if x!=ph(r): continue
        best=R
    return best
def answer2(P,m):
    t=P.t;n=len(t[0]);c=B.case(t); t2,L,fam=tcall(t,m)
    if c in('del','successor') or(c=='limit' and m==0):
        pi=dict(P.pi);del pi[n]; return Pair(t2,P.X[:P.pi[n-1]],pi),None
    x=P.phi(n)
    if not P.good(n,x): return None,'control'
    X=P.X[:x]; e=xexp(X,1)
    if c!='M' and e:
        Y=e[0][:x]; a=P.phi(t[0][-1][-3])
        if Y[-1][:2]!=(1,(a,x)): return None,'limit row'
        e=xexp(Y,2**m-1)
    if not e: return None,'undefined copy'
    X2,L2,fam2=e; pos={lb:i for i,lb in enumerate(L2,1)}; last={}
    for i,lb in enumerate(L2,1): last[lb[:2]]=i
    pi={}; an=t[0][-1][:-1]
    for i,(o,k,j) in enumerate(L,1):
        ox=P.pi[o] if o!=n or c!='M' else x
        if (ox,k) not in last: return None,'copied row missing'
        pi[i]=last[(ox,k)] if j is None or j==fam.get((o,k)) else ('f',o,k,j,i)
    Q=Pair(t2,X2,pi)
    for i in range(1,len(L)+1):
        v=pi[i]
        if isinstance(v,tuple):
            _,o,k,j,_=v; u=fam[(o,k)]; first=i-j; T0=t2[0][first+u-1]; l=t2[1][first+u-1]-u
            R=star(P,o)
            if R is None: return None,'no R*'
            s=fam2.get((R,k),[]); tp=Q.phi(T0[l+j])
            if tp not in s: return None,'chain point %d not in %s'%(tp,s)
            pi[i]=pos[(R,k,0)]+s.index(tp)
            if j==0:
                b,e1=AA(t,o); pr,li=b[-e1-1],b[-e1]; oldp=P.X[R-1][1][-P.X[R-1][0]-1]
                key=('T completes','lim=min' if li==an[0] else 'both sources' if pr>=an[0] else 'other','R*=phi(r)' if R==P.phi(o) else 'R* later','p(R*)=phi(p)' if oldp==P.phi(pr) else 'p(R*) extra','p(r) short' if pr>3 and kind(*AA(t,pr))=='short' else 'p(r) other')
                cnt[key]+=1
                if key not in ex or n<ex[key][0]: ex[key]=(n,'r',o,'p,lim',pr,li,sh(t),'X',shX(P.X[3:]))
    return Q,None
def check2(Q):
    bad=check(Q)
    for r in range(3,len(Q.t[0])+1):
        a,l=AA(Q.t,r)
        if l>=2 and kind(a,l)=='medium':
            R=star(Q,r)
            if R is None: bad.append(('G',r))
            else: cnt['R*','=phi(r)' if R==Q.phi(r) else 'later']+=1
    return bad
def walk(seed,sec,cap,start,every=1):
    rng=random.Random(seed); t0=time.time(); fails=[]
    S=dict(D=DD,p_start=B.P_START,p_init=B.P_INIT)
    while time.time()-t0<sec:
        nm=start or rng.choice(('D','D','p_start','p_init')); P=Pair(S[nm]) if nm in S else Pair(T_(nm)); w=rng.choice((.03,.1,.3))
        for s in range(3000):
            c=B.case(P.t)
            if c=='zero': break
            m=1 if c!='limit' else 0 if rng.random()<w else rng.choice((1,1,2))
            if len(tcall(P.t,m)[0][0])>cap:
                if c=='limit': m=0
                else: break
            Q,why=answer2(P,m); cnt['calls',nm]+=1
            b=check2(Q) if Q else [why]
            if b: fails.append((len(P.t[0]),nm,b[:3],sh(P.t),shX(P.X[3:]))); cnt['FAIL',nm,str(b[0])[:12]]+=1; break
            P=Q
    for k,v in sorted(cnt.items(),key=str): print(k,v)
    for k,v in ex.items():
        if 'p(R*) extra' in k: print(k,str(v)[:900])
    for f in sorted(fails,key=lambda f:f[0])[:2]: print('FAIL',str(f)[:1500])
if __name__=='__main__': walk(int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]),sys.argv[4] if len(sys.argv)>4 else None)
