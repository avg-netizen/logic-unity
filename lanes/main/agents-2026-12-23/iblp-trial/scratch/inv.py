"""Tracks a tape T (Qi) and a diagram X (outside operation, iblp.py) through calls, with a map pi: row of T -> row of X.
phi(v)=pi(v-1)+1 for v>=2 (v is the top point of row v-1), phi(0)=0, phi(1)=1.  Rows and points 1-based as in the texts."""
import sys,random,collections
sys.path.insert(0,'/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/matrix-tapes/scratch')
from iblp import *
# ---- the tape side with labels (source row, copy number, place in the family)
def tcopy(rows,steps,lab,k):
    q=copied_len=B.copied((rows,steps)); n=len(rows); a=rows[-1][-steps[-1]-2]
    L=lab[:-1]+[(lab[a-1+i][0],lab[a-1+i][1]+k,lab[a-1+i][2]) for i in range(len(q[0])-n+1)]
    return q[0],q[1],L
def tcall(t,m):
    """returns T', labels; labels (i,k,j,u): row i of T, copy k, member j of a family with u chain points (sources phi-able), None"""
    c=B.case(t); n=len(t[0]); lab=[(i,0,0) for i in range(1,n+1)]
    if c in('del','successor') or(c=='limit' and m==0): return B.delete(t),[(i,0,None) for i in range(1,n)],{}
    if c=='limit':
        a=t[0][-1][-3]; q=B.delete(t); L=lab[:-1]
        for r in range(m):
            n1=len(q[0]); q=(q[0]+((a,n1+1,n1+2),),q[1]+(1,)); x,y,L=tcopy(q[0],q[1],L+[(0,0,0)],2**r); q=(x,y)
        return q,[(i,k,None) for i,k,_ in L],{}
    x,y,L=tcopy(t[0],t[1],lab,1); q=(x,y); L=[(i,k,None) for i,k,_ in L]; fam={}
    for i in reversed(range(1,len(q[0])+1)):
        if not B.suitable(q,i): continue
        s,l=q[0][i-1],q[1][i-1]; xs=[s[l]]
        while xs[-1]>s[l-1]: xs.append(q[0][xs[-1]-1-1+0][-3] if False else q[0][xs[-1]-1][-3])
        ch=sorted(xs[1:-1])
        if not ch: continue
        q=B.comp(q,i,ch); lb=L[i-1]; L=L[:i-1]+[lb[:2]+(j,) for j in range(len(ch)+1)]+L[i:]; fam[lb[:2]]=len(ch)
    assert q==B.M(t)
    return q,L,fam
# ---- the diagram side with labels
def xexp(X,m):
    n=len(X)
    if m==0 or piv(X[-1])==0: return X[:-1],[(i,0,0) for i in range(1,n)],{}
    Y=X; lab=[(i,0) for i in range(1,n+1)]
    for _ in range(m):
        p=piv(Y[-1]); N=len(Y); Z=copy1(Y)
        if Z is None: return None
        lab=lab[:-1]+[(a,b+1) for a,b in lab[p-1:]]; Y=Z; assert len(lab)==len(Y)
    src=list(Y[n-1:-1]); sl=lab[n-1:-1]; D=list(X[:-1]); book=[[] for _ in D]; L=[(i,0,0) for i in range(1,n)]; fam={}
    while src:
        r=markc(D,book,src.pop(0)); lb=sl.pop(0); N=len(D)+1; f_,s=native(D,r,N); D+=f_; book+=[s]+[[]]*(len(f_)-1)
        L+=[lb+(j,) for j in range(len(f_))]
        if s:
            fam[lb]=s; f=lambda v:v+len(s) if v>N else v
            src=[(q[0],tuple(map(f,q[1])),tuple(map(f,q[2]))) for q in src]
    return tuple(D),L,fam
def act(l,a):
    """pivot and the moves of the points below the pivot"""
    k=len(a)-l-1
    if k<0: return None,{}
    return a[k],{a[i]:a[i+l] for i in range(k)}
class Pair:
    def __init__(s,t,X=None,pi=None):
        s.t=t; s.X=X or rd(t); s.pi=pi or {i:i for i in range(1,len(t[0])+1)}
    def phi(s,v): return v if v<2 else s.pi[v-1]+1
    def good(s,i,c):
        """can row c of X do what row i of T does?"""
        r,l=s.t[0][i-1],s.t[1][i-1]; p,f=act(l,r[:-1]); P,F=act(*s.X[c-1][:2])
        if p is None or p<1: return P is None or P<1 or True
        if P!=s.phi(p): return False
        A=s.X[c-1][1]
        if s.phi(r[0])!=A[0]: return False
        return all(F.get(s.phi(x))==s.phi(y) for x,y in f.items() )
    def block(s,i): return range(s.pi.get(i-1,0)+1,s.pi[i]+1)
    def chainok(s,i):
        """from the first row of block i down by "last point but one" one meets phi of the last point but one of row i of T"""
        want=s.phi(s.t[0][i-1][-3]); x=s.phi(i)
        while x>want:
            w=s.X[x-1][1]; x=w[-2] if len(w)>1 else 0
        return x==want
def answer(P,m,mode):
    """one Qi call, answered in X; returns new Pair or (None,why)"""
    t=P.t;n=len(t[0]);c=B.case(t); t2,L,fam=tcall(t,m)
    if c in('del','successor') or(c=='limit' and m==0):
        pi=dict(P.pi);del pi[n]; return Pair(t2,P.X[:P.pi[n-1]],pi),None
    cs=[x for x in P.block(n) if P.good(n,x)]
    if not cs: return None,'no control row'
    x=cs[mode]; X=P.X[:x]
    if c=='M': e=xexp(X,1)
    else:
        e=xexp(X,1)
        if e:
            Y=e[0][:x]; a=P.phi(t[0][-1][-3])
            if Y[-1][:2]!=(1,(a,x)): return None,'limit row %s'%shX((Y[-1],))
            e=xexp(Y,2**m-1)
    if not e: return None,'undefined copy'
    X2,L2,fam2=e; pos={lb:i for i,lb in enumerate(L2,1)}; last={}
    for i,lb in enumerate(L2,1): last[lb[:2]]=i
    pi={}
    for i,(o,k,j) in enumerate(L,1):
        ox=P.pi[o] if o!=n or c!='M' else x
        if (ox,k) not in last: return None,'copied row missing'
        if j is None or j==fam.get((o,k)): pi[i]=last[(ox,k)]
        else: pi[i]=('f',(ox,k),j,i)
    # intermediate rows of a family completed in T: the chain points of T are compared with those of X
    Q=Pair(t2,X2,pi)
    for i in range(1,len(L)+1):
        v=pi[i]
        if isinstance(v,tuple):
            _,lb,j,_=v; u=fam[L[i-1][:2]]; first=i-j; s=fam2.get(lb,[]); T0=t2[0][first+u-1]; l=t2[1][first+u-1]-u
            tp=Q.phi(T0[l+j])                              # j-th chain point
            base=pos[lb+(0,)]
            if tp not in s: return None,'chain point %d not in %s'%(tp,s)
            pi[i]=base+s.index(tp)
    return Q,None
def check(Q,full=True):
    bad=[]
    for i in range(4,len(Q.t[0])+1):
        if not Q.good(i,Q.phi(i)): bad.append(('action',i))
        if not Q.chainok(i): bad.append(('chain',i))
    return bad
def run(start,rng,steps,cap,mode=0):
    P=Pair(start)
    for k in range(steps):
        c=B.case(P.t)
        if c=='zero': return 'end',k,P,None
        m=rng.choice((0,1,1,1,2)) if c=='limit' else 1
        if len(tcall(P.t,m)[0][0])>cap: 
            m=0
            if c!='limit': return 'long',k,P,None
        Q,why=answer(P,m,mode)
        if Q is None: return why.split('(')[0][:24] if why else '?',k,P,(m,why)
        if any(a>=b for a,b in zip([Q.pi[i] for i in sorted(Q.pi)],[Q.pi[i] for i in sorted(Q.pi)][1:])): return 'pi not increasing',k,P,(m,Q)
        b=check(Q)
        if b: return 'check '+b[0][0],k,P,(m,b,Q)
        P=Q
    return 'steps',steps,P,None
if __name__=='__main__':
    rng=random.Random(int(sys.argv[1])); cnt=collections.Counter(); first={}; ext=0
    for r in range(int(sys.argv[2])):
        for nme,s in(('D',DD),('p_start',B.P_START),('p_init',B.P_INIT)):
            w,k,P,d=run(s,rng,int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]) if len(sys.argv)>5 else 0); cnt[(nme,w)]+=1; ext+=len(P.X)>len(P.t[0])
            if w not in('end','long','steps') and (w not in first or len(P.t[0])<len(first[w][2].t[0])): first[w]=(nme,k,P,d)
    print(dict(cnt),'runs ending with extra rows in X',ext)
    for w,(nme,k,P,d) in first.items():
        print('--',w,nme,'after',k,'rows',len(P.t[0]),len(P.X)); print('  T',sh(P.t)[:900]); print('  X',shX(P.X[3:])[:900]); print('  pi',[P.pi[i] for i in sorted(P.pi)]); print('  ',d[:2]); 
        if len(d)>2: print('  T2',sh(d[2].t)[:900]);print('  X2',shX(d[2].X[3:])[:1200]);print('  pi2',[d[2].pi[i] for i in sorted(d[2].pi)])
