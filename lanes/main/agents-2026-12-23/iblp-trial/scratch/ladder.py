"""ladder.py seed seconds cap [start] [guided]: the covering with the ladder condition (L); see PROOF.md.
Partners of T's new rows: the ladder rows with pivot phi(s_j).  After every call: (F1),(F2),(Q) at all rows, (L1)-(L4) at all medium rows with step>=2, phi increasing."""
import time; from inv import *; from sep import AA,kind
cnt=collections.Counter(); ex={}
typ=lambda L,A:'short' if len(A)<2*L else 'medium' if len(A)==2*L else 'long'
def ladder(P,r):
    """the ladder of row r, or a reason why there is none"""
    a,l=AA(P.t,r); k=len(a)-l; ph=P.phi; R=ph(r); out=[]; e=ph(a[-l-1])
    while True:
        if R is None or R>P.pi[r]: return None,'(L1) no next row'
        L,A,M=P.X[R-1]
        if A[-L-1]!=e: return None,'(L1) pivot'
        F={A[i]:A[i+L] for i in range(len(A)-L)}
        if A[0]!=ph(a[0]) or any(F.get(ph(a[i]))!=ph(a[i+l]) for i in range(k-1)): return None,'(L2) old pairs'
        out.append((e,R))
        if any(F.get(x)!=y for x,y in out): return None,'(L2) ladder pairs'
        if any(y not in M for x,y in out[:-1]): return None,'(L3)'
        e=A[-L]
        if e==ph(a[-l]): return (out,None) if typ(L,A)=='medium' else (None,'(L4) last')
        if typ(L,A)!='short': return None,'(L4) not last'
        R=next((c for c in range(R+1,P.pi[r]+1) if P.X[c-1][1][-P.X[c-1][0]-1]==e),None)
def answer3(P,m):
    t=P.t;n=len(t[0]);c=B.case(t); t2,L,fam=tcall(t,m)
    if c in('del','successor') or(c=='limit' and m==0):
        pi=dict(P.pi);del pi[n]; return Pair(t2,P.X[:P.pi[n-1]],pi),None
    x=P.phi(n); X=P.X[:x]; e=xexp(X,1)
    if c!='M' and e:
        Y=e[0][:x]
        if Y[-1][:2]!=(1,(P.phi(t[0][-1][-3]),x)): return None,'limit row'
        e=xexp(Y,2**m-1)
    if not e: return None,'undefined copy'
    X2,L2,fam2=e; last={}
    for i,lb in enumerate(L2,1): last[lb[:2]]=i
    pi={}; prev=0; done=0
    for i,(o,k,j) in enumerate(L,1):
        ox=P.pi[o] if o!=n or c!='M' else x; pi[i]=last[(ox,k)]          # end of the block of the source row
    Q=Pair(t2,X2,pi)
    for i,(o,k,j) in enumerate(L,1):
        if j is None or (o,k) not in fam: continue
        u=fam[(o,k)]
        if j<u:                                                          # phi'(first+j+1) = row of the block with pivot phi(s_{j+1})
            first=i-j; T0=t2[0][first+u-1]; l=t2[1][first+u-1]-u; tp=Q.phi(T0[l+j]); end=last[(P.pi[o],k)]
            c1=next((c for c in range(Q.phi(first)+1,end+1) if X2[c-1][1][-X2[c-1][0]-1]==tp),None)
            if c1 is None: return None,'no ladder row with pivot %d'%tp
            pi[i]=c1-1
            if j==0:
                lad,_=ladder(P,o); a,l0=AA(t,o); mn=t[0][-1][0]
                key=('T completes','lim=min' if a[-l0]==mn else 'both sources','ladder of length %s'%(1 if len(lad)==1 else '>1')); cnt[key]+=1
                e2=lad[-1][0]
                if len(lad)>1: ex.setdefault(key,(sh(t),'r',o,lad))
    return Q,None
def check3(Q):
    bad=check(Q); v=[Q.pi[i] for i in sorted(Q.pi)]
    if any(a>=b for a,b in zip(v,v[1:])) or v[-1]>len(Q.X): bad.append(('phi',0))
    for r in range(3,len(Q.t[0])+1):
        a,l=AA(Q.t,r)
        if l>=2 and kind(a,l)=='medium':
            lad,why=ladder(Q,r); cnt['ladder',why or ('length 1' if len(lad)==1 else 'length 2-4' if len(lad)<5 else 'longer')]+=1
            if why: bad.append((why,r))
    return bad
G=T((2,3,4,5),(2,3,4,5,6),(2,3,6,7),(0,1,2,6,7,8),(0,1,2,3,6,7,8,9),(6,7,8,9,10),(2,3,10,11))
def cutp(P,n): return Pair((P.t[0][:n],P.t[1][:n]),P.X[:P.pi[n]],{i:P.pi[i] for i in range(1,n+1)})
def lead(target):
    """the pair for a tape below D, with the diagram that the calls from D really give"""
    P=Pair(DD)
    while P.t!=target:
        n=0; t=P.t
        while n<min(len(t[0]),len(target[0])) and t[0][n]==target[0][n] and t[1][n]==target[1][n]: n+=1
        if n==len(t[0]): return None
        if len(t[0])>n+1: P=cutp(P,n+1)
        elif n==len(target[0]): P=cutp(P,n)
        else:
            c=B.case(t)
            if c in('zero','del','successor'): return None
            m=1
            while c=='limit' and len(tcall(t,m)[0][0])<=n: m+=1
            P,why=answer3(P,m)
            if P is None: return None
            assert not check3(P)
    return P
def walk(seed,sec,cap,start=None):
    GP=lead(G); print('G led from D:',GP is not None); rng=random.Random(seed); t0=time.time(); fails=[]; pools=[[],[],[]]
    S=dict(D=DD,p_start=B.P_START,p_init=B.P_INIT,G=G)
    while time.time()-t0<sec:
        nm=start or rng.choice(('D','G','G','G','p_start','p_init'))
        pool=rng.choice([p for p in pools if p] or [[]])
        if pool and rng.random()<.97: nm,P=rng.choice(pool)
        else: P=GP if nm=='G' and GP else Pair(S[nm])
        w=rng.choice((.03,.1,.3,.5))
        for s in range(60 if pool else 1500):
            c=B.case(P.t)
            if c=='zero': break
            m=1 if c!='limit' else 0 if rng.random()<w else rng.choice((1,1,2))
            if len(tcall(P.t,m)[0][0])>cap:
                if c=='limit': m=0
                else:                                                    # cut some last rows instead
                    n=rng.randrange(6,len(P.t[0])); P=Pair((P.t[0][:n],P.t[1][:n]),P.X[:P.pi[n]],{i:P.pi[i] for i in range(1,n+1)}); continue
            Q,why=answer3(P,m); cnt['calls',nm]+=1
            b=check3(Q) if Q else [why]
            if b: fails.append((len(P.t[0]),nm,b[:3],sh(P.t),shX(P.X[3:]))); cnt['FAIL',nm,str(b[0])[:30]]+=1; break
            P=Q
            N=len(P.t[0]); lr=[r for r in range(4,N+1) if P.phi(r)<P.pi[r] and AA(P.t,r)[1]>1 and kind(*AA(P.t,r))=='medium']
            if lr:
                a,l=AA(P.t,N); hot=B.case(P.t)=='M' and any(a[-l-1]<=r<a[-l] for r in lr); cnt['pair with a long ladder',nm,'copied by the next call' if hot else 'last row' if lr==[N] else 'other']+=1
                pl=pools[2 if hot else 1 if lr!=[N] else 0]
                if len(pl)<300: pl.append((nm,P))
                else: pl[rng.randrange(300)]=(nm,P)
    for k,v in sorted(cnt.items(),key=str): print(k,v)
    for k,v in ex.items(): print(k,str(v)[:500])
    for f in sorted(fails,key=lambda f:f[0])[:2]: print('FAIL',str(f)[:1500])
if __name__=='__main__': walk(int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]),sys.argv[4] if len(sys.argv)>4 else None)
