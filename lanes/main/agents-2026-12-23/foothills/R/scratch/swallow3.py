# As swallow2.py, and kinds with bound 0 above the last unlimited kind t: one more constructor g_i above F for each (as in wordterm.py).
#   python3 swallow3.py B-scratch 1,u,0 L        or  .. 1,u,0 rnd count maxlength seed
#   with leading u's (u,1,u): K levels; the kinds up to the last of them (s) are walls and are collapsed to their own level
# Rules as in bounds.py: a child of kind j in a point of kind k on the ground: c = number of bounds 1 among the kinds <= min(j,k).
import sys, functools, random
sys.dont_write_bytecode=True
sys.path.insert(0,sys.argv[1])
import wordterm as T, bounds
from ladder import forest
S=T.S; PT=lambda i:('p',i)
class Map:
    def __init__(s,b):
        s.t=max(i for i,x in enumerate(b,1) if x=='u'); s.K=sum(x=='u' for x in b); s.s=next((i for i,x in enumerate(b[:s.t]) if x!='u'),s.t-1)
        s.f=next(i for i in range(s.s+1,s.t+1) if b[i-1]=='u'); assert all(x=='u' for x in b[s.f-1:s.t]) and not any(b[s.t:])   # u..u, 0/1.., u..u, 0..0
        s.m=dict(enumerate(b,1)); s.a=s.t+3; s.memo={}
        # markers for the kinds on the ground: each above all that a lower kind can hold
        z=lambda k,i: (lambda u: s.mk(u,s.mk(PT(i),u)))(s.mk(PT(s.a+2*k),PT(s.a+2*k+1)))
        s.MK={k:z(k,0) for k in range(s.s+1,s.t+1)}; s.M1={k:z(k,1) for k in s.MK}
    def mk(s,x,y): return T.mk(s.K,0,x,y)
    def tag(s,i,x): return s.mk(PT(i+1),x)
    def ones(s,j): return sum(1 for l in range(s.s+1,min(j,s.f-1)+1) if s.m[l]==1)
    def lst(s,E,t,first):
        I=[]
        for e in E:
            while I and S.cmp(I[-1],e)<0: I.pop()
            I.append(e)
        for e in I: t=s.mk(e,t) if t else s.mk(e,s.mk(first,e))
        return t
    def build(s,E,k=0):
        """E: entries, or (i, entry) for a point of kind t + i"""
        first=s.M1[k] if k else PT(0); t=None; i=0
        while i<len(E):
            j=i
            if isinstance(E[i][0],int):
                while j<len(E) and E[j][0]==E[i][0]: j+=1
                t=T.mk(s.K,E[i][0],t or (s.M1[k] if k else PT(0)),s.lst([x for _,x in E[i:j]],None,first))
            else:
                while j<len(E) and not isinstance(E[j][0],int): j+=1
                X=E[i:j]
                if t:
                    q=0
                    while q<len(X) and S.cmp(X[q],t)>=0: q+=1
                    if q: t=s.mk(t,s.lst(X[:q],None,first))
                    X=X[q:]
                t=s.lst(X,t,first)
            i=j
        return t or (s.M1[k] if k else s.mk(PT(0),PT(1)))
    def down(s,t,n):
        for l in range(s.K-1,n-1,-1): t=('t',l,t)
        return t
    def lev(s,j): return s.s+max(0,min(j,s.t)-s.f+1)       # number of unlimited kinds <= j, for j > s
    def C(s,L,n=None):
        """contents L of a wall, collapsed to level n (default: the level just below the top)"""
        n=s.s if n is None else n
        if (L,n) not in s.memo:
            o=[]
            for k,R in L:
                if k<=s.s: o.append(s.tag(0,s.C(R,k)))
                elif k<=s.t: o.append(s.mk(s.MK[k],s.mk(s.M1[k],s.down(s.E(k,R),s.lev(k))) if s.f<=k<s.t else s.E(k,R)))
                else: o.append((k-s.t,s.mk(s.MK[s.t],s.E(k,R))))
            s.memo[L,n]=s.down(s.build(o),n)
        return s.memo[L,n]
    def E(s,k,R):
        o=[]
        for q,(j,U) in enumerate(R):
            if j<=s.s: o.append(s.tag(0,s.C(U,j)))
            elif j>=s.f and k>=s.f:
                x=s.tag(min(j,s.t),s.down(s.deep(j,U,R[:q]),s.lev(j))); o.append(x if j<=s.t else (j-s.t,x))
            else:
                c=s.ones(min(j,k))
                if s.m[j]==1 and j<=k and not any(l>s.s and s.ones(min(l,j)) for l,_ in U): v=s.C(U)
                else: v=s.C(R[:q+1])
                # after a child of greater kind (it stops here): what is reached in this point must stay below the entry
                w=s.C(R[:q+1]) if j<=k and any(l>k for l,_ in R[:q]) else v
                o.append(s.tag(c,v if v==w else s.down(s.mk(v,w),s.s)))
        return s.build(o,min(k,s.t))
    def deep(s,k,U,P):
        o=[]
        for q,(j,X) in enumerate(U):
            if j<=s.s: o.append(s.tag(0,s.C(X,j)))
            elif j>=s.f:
                x=s.tag(min(j,s.t),s.down(s.deep(j,X,U[:q]),s.lev(j))); o.append(x if j<=s.t else (j-s.t,x))
            elif s.ones(j): o.append(s.tag(0,s.C(P+((k,U),)))); break
            else: o.append(s.tag(0,s.C(U[:q+1])))
        return s.build(o)
def sample(N,m,cnt,ml,seed):
    r=random.Random(seed); A=set()
    while len(A)<cnt:
        w=(0,N)
        for _ in range(r.randint(3,40)):
            w=bounds.step(w,r.choice((2,2,3,4)),m) if w[-1] else w[:-1]
            w=w[:r.randint(max(1,(2*len(w))//3),len(w))][:ml]
            if len(w)<4: break
            A.add(w)
    return A
if __name__=="__main__":
    a=sys.argv; b=[x if x=='u' else int(x) for x in a[2].split(',')]; N=len(b)+2
    m={i:99 if x=='u' else x for i,x in enumerate(b+[0],1)}
    m2=dict(m)
    if a[-1][:2]=='as': m2={i:99 if x=='u' else int(x) for i,x in enumerate(a[-1][2:].split(',')+['0'],1)}; a=a[:-1]   # words of another list
    W=sorted(sample(N,m2,*map(int,a[4:7])) if a[3]=='rnd' else bounds.words(N,int(a[3]),m2))
    M=Map(b); V=[M.C(T.kinds(forest(w)),0) for w in W]
    bad=sorted([(x,y) for x,y,p,q in zip(W,W[1:],V,V[1:]) if S.cmp(p,q)>=0],key=lambda p:(max(map(len,p)),p))
    print("map for",a[2],"words of",m2,"number",len(W),"longest",max(map(len,W)),"wrong",len(bad),bad[:3],flush=True)
