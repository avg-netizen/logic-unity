# Test of the lower bounds: a map e from ordinal notations below the claimed size into the collapse, built from the table and
# the states only (NOTE.md, section 10, step 4), checked to be strictly increasing on ALL notations with at most K signs.
#   python3 embed.py test K 2 2       the claimed sizes
#   python3 embed.py control K 2 2    every level in turn is claimed to have one record more than it has (or a product too
#                                     early): the size becomes too large and the test must fail
import sys
from ordinal import *
sys.setrecursionlimit(100000)
W1=nat(1)
def parts(x):  # pairs (principal term as ordinal, multiplicity)
    return [(mkO(((p,1),)),n) for p,n in OL[x]]
def lead(x): return mkO(((OL[x][0][0],1),))
def isnat(x): return x==Z or (len(OL[x])==1 and OL[x][0][0]==ONE)
def num(x): return OL[x][0][1] if x!=Z else 0
def lsub(a,x):   # -a + x for a <= x
    if a==Z: return x
    A,X=list(OL[a]),list(OL[x])
    while A and X and A[0]==X[0]: A.pop(0); X.pop(0)
    if not A: return mkO(tuple(X))
    if A[0][0]==X[0][0]: X[0]=(X[0][0],X[0][1]-A[0][1])
    return mkO(tuple(X))
def logw(x): return lg(OL[x][0][0])      # leading exponent
def mprin(x):
    """greatest w^(w^j) <= x (x >= w): returned with its vector of Veblen places (j) or (.., a1, a0)"""
    g=logw(x); j=logw(g); X=om(om(j)); p=OL[X][0][0]; t=PL[p]
    # w^(w^j) = j if j is an epsilon number
    if len(t)>1: return X,t
    return X,(j,)
def divrem(x,X):
    """x = X*z + r, r < X, X = w^E"""
    E=logw(X); z=Z; r=[]
    zz=[]
    for p,n in OL[x]:
        g=lg(p)
        if cmpO(g,E)>=0: zz.append((OL[om(lsub(E,g))][0][0],n))
        else: r.append((p,n))
    return mkO(tuple(zz)),mkO(tuple(r))
class NoTerm(Exception): pass
class Emb:
    """claims: list per level (constructor, m claimed, poly claimed)"""
    def __init__(self,s,extra=None):
        self.s=s; d,n=s.d,len(s.ars); self.memo={}; self.memb={}
        st=("lin",0,s.atoms); self.prov=[]; self.unary=[]; self.kit=None
        for lv,p in enumerate(sorted({d[c][0] for c in range(n)})):
            cs=[c for c in range(n) if d[c][0]==p]; m=max(len(s.recs[c]) for c in cs); poly=s.poly(cs,m)
            c=next(c for c in cs if len(s.recs[c])==m and (not poly or s.poly([c],m)))
            m0,poly0=m,poly
            if extra==(lv,"m"): m+=1; poly=True
            if extra==(lv,"poly"):
                poly=True
            if st[0]=="lin":
                self.unary.append(c)
                if m==1 and poly: self.kit=("C",c,None)
                elif m==2 and not poly: self.kit=("D",c,None)
                elif m==2: self.kit=("C",c,0); self.prov.append((c,(),2,1))
                elif m>=3: self.kit=("C" if self.has_poly(c) else "D",c,0); self.prov.append((c,(),m,1))
            else:
                b=(0,)*(m-len(st[1]))+st[1]
                self.prov.append((c,tuple(b[:len(b)-m+1]) if m>1 else tuple(b),m,0))
            st=s.after(st,m,poly)
        self.size=s.value_of_state(st); self.st=st
    def pl(self,c): return self.s.d[c][1::2]
    def has_poly(self,c):
        """some place is compared after the greatest one and lies above the record before it"""
        pl=self.pl(c); g=pl.index(max(pl)); r=self.s.recs[c]; return any(a>pl[r[-2]] for a in pl[g+1:])
    # ---- successor-like steps
    def pt(self,i): return ("at",i)
    def up(self,t,k=1):
        """k-th step above t: by the lowest constructor, other arguments the lowest points"""
        for _ in range(k): t=self.next(t)
        return t
    def next(self,t):
        c=self.unary[0]; k=self.s.ars[c]
        if t[0]=="at":
            if t[1]+1<self.s.atoms: return ("at",t[1]+1)
            return (c,tuple(self.pt(i) for i in range(k)) if k==self.s.atoms else tuple(self.pt(i) for i in range(k-1))+(t,))
        return (c,tuple(self.pt(i) for i in range(k-1))+(t,))
    def mk(self,c,fix):
        """term of c with given arguments at some places; the others follow the preceding given one by small steps,
        lowest places by points"""
        k=self.s.ars[c]; a=[None]*k
        for i in range(k):
            if i in fix: a[i]=fix[i]
            elif i==0: a[i]=self.pt(0)
            else: a[i]=self.up(a[i-1])
        col=self.col
        for x,y in zip(a,a[1:]):
            if col.cmp(x,y)>=0: raise NoTerm("arguments not increasing")
        return (c,tuple(a))
    # ---- numbers
    def fin(self,n): return self.up(self.pt(0),n)
    # ---- unary words, for sizes w^(w^(a-1))
    def word(self,x,j,B):
        """x < w^(w^j), levels 0..j, over B"""
        if j==0: return self.up(B,num(x))
        z,r=divrem(x,om(om(nat(j-1))))
        if z!=Z:
            y=self.word(lsub(W1,z),j,B); c=self.unary[j]; k=self.s.ars[c]
            B=self.mk(c,{k-1:self.up(y,k)})
        return self.word(r,j-1,B)
    # ---- the map
    def e(self,x):
        if x not in self.memo: self.memo[x]=self.e0(x)
        return self.memo[x]
    def e0(self,x):
        if self.kit is None or self.st==("veb",(),self.st[2]): return self.word(x,len(self.unary)-1,self.pt(0))
        if isnat(x): return self.fin(num(x)+self.s.atoms)
        if self.kit[0]=="C":
            X,w=mprin(x); A=self.X(w)
            if x==X: return A
            E=logw(X); g=logw(x)            # x = X^n*c + r
            z=x; n=0; r=Z
            while cmpO(logw(z),E)>=0 if z!=Z and not isnat(z) else False:
                z,_=divrem(z,X); n+=1
            Xn=pw(X,n); c,r=divrem(x,Xn)
            t=A
            for _ in range(5*(n-1)): t=self.pair(self.pt(0),t)     # room for the pairs of X^(n-1)*c + r
            for q in (c,r): t=self.pair(self.e(q),t)
            return t
        return self.eb(x,None)
    def pair(self,q,y):
        """pairs with y compared before q, q < y"""
        c,f=self.kit[1],self.kit[2]; pl=self.pl(c); k=len(pl); y=self.up(y,k); rec=[pl[i] for i in self.s.recs[c]]
        after=[a for a in pl[pl.index(k-1)+1:] if f is None or len(rec)<2 or a>rec[-2]]
        if not after: raise NoTerm("no place for a pair")
        q=self.up(q,k+1); fix={k-1:y,after[0]:q}
        if f is not None:
            for a in rec[:-1]: fix[a]=self.pt(a)
        return self.mk(c,fix)
    def eb(self,x,B):
        """kit D: x over the base B"""
        if (x,B) in self.memb: return self.memb[x,B]
        if isnat(x): r=self.up(B,num(x)) if B is not None else self.fin(num(x)+self.s.atoms)
        else:
            X,w=mprin(x); z,r0=divrem(x,X); c,f=self.kit[1],self.kit[2]
            have=self.has(w)
            if B is None and have:
                E=self.X(w)
                B1=E if z==W1 else self.stage(E,self.eb(lsub(nat(2),z),self.up(E,2*self.s.L)))
            else:
                lab=self.X(w) if have else self.lab(w)
                B1=self.stage(lab,self.eb(lsub(W1,z),B if B is not None else self.up(lab,2*self.s.L)))
            r=self.eb(r0,B1) if r0!=Z else B1
        self.memb[x,B]=r
        return r
    def lab(self,w):
        if len(w)>1: raise NoTerm("no term for phi%s"%(tuple(show(a) for a in w),))
        return self.up(self.e(w[0]),1)
    def stage(self,x,y):
        """kit D: stage x (after the numbers), y-th point"""
        c,f=self.kit[1],self.kit[2]; pl=self.pl(c); k=len(pl)
        rec=[pl[i] for i in self.s.recs[c]]
        fix={rec[-1]:self.up(y,k),rec[-2]:x} if len(rec)>1 else {rec[-1]:self.pair0(x,y)}
        if f is not None and len(rec)>2:
            for i,a in enumerate(rec[:-2]): fix[a]=self.pt(a)
        return self.mk(c,fix)
    def pair0(self,x,y): return self.up(y if self.col.cmp(x,y)<0 else x,2)
    def match(self,w):
        for c,b,m,sh in reversed(self.prov):
            if m>1 and len(b)>0: beta=b[:-0] if False else b
            else: beta=b
            v=(Z,)*(max(0,len(beta)+m-len(w)))+tuple(w)
            hd=v[:len(v)-m]
            hb=(Z,)*(len(hd)-len(beta))+tuple(nat(i) for i in beta)
            if len(hd)>=len(beta) and hd==hb: return c,v[len(v)-m:],m,sh
        return None
    def has(self,w): return self.match(w) is not None
    def X(self,w):
        """the term for the multiplicatively closed ordinal with places w"""
        r=self.match(w)
        if r is None: raise NoTerm("no term for phi%s"%(tuple(show(a) for a in w),))
        c,y,m,sh=r; rec=[self.pl(c)[i] for i in self.s.recs[c]]; k=self.s.ars[c]
        # ranks u_1 < u_2 < ... : u_s = u_(s-1) + 1 + y_s
        u=Z; us=[]
        for i,a in enumerate(y):
            u=add(add(u,W1),a); us.append(u)
        ts=[self.up(self.e(v),(k+1)*(i+1)) for i,v in enumerate(us)]
        while len(ts)>len(rec): ts=[self.up(ts[1],1)]+ts[2:] if len(ts)==2 else [ts[1]]+ts[2:]
        return self.mk(c,{a:t for a,t in zip(rec,ts)})
# ---------- all notations with at most K signs below a bound
def notations(K,top,places):
    by={0:[Z]}; seen={Z}; princ=[]
    prin={}
    for n in range(1,K+1):
        new=[]
        # principal terms with n signs: one sign and the arguments
        def tup(k,r):
            if k==0:
                if r==0: yield ()
                return
            for i in range(r+1):
                for a in by.get(i,[]):
                    for t in tup(k-1,r-i): yield (a,)+t
        ps=set()
        for k in range(1,places+1):
            for t in tup(k,n-1):
                if k>1 and t[0]==Z: continue
                x=ph(*t)
                if x not in seen: ps.add(x)
        prin[n]=ps; new=set(ps)
        for i in range(1,n):
            for a in prin[i]:
                for b in by[n-i]:
                    if b!=Z and cmpP(OL[a][0][0],OL[b][0][0])>=0:
                        x=add(a,b)
                        if x not in seen: new.add(x)
        by[n]=[x for x in new]; seen|=new
    return sorted((x for x in seen if cmpO(x,top)<0),key=functools.cmp_to_key(cmpO))
def run(em,ars,K,cache={}):
    top=em.size; s=em.s; pl=max(2,len(em.st[1])+1 if em.st[0]=="veb" else 1)
    if (K,top) not in cache: cache[K,top]=notations(K,top,pl)
    N=cache[K,top]
    col=Col.__new__(Col); col.s=s; col.memo={}; em.col=col
    prev=None; bad=[]
    for x in N:
        try: t=em.e(x)
        except NoTerm as err: bad.append((show(x),str(err))); continue
        if prev is not None and col.cmp(prev[1],t)>=0: bad.append((show(prev[0]),show(x),"order"))
        prev=(x,t)
    return len(N),bad
if __name__=="__main__":
    mode,K,ars=sys.argv[1],int(sys.argv[2]),list(map(int,sys.argv[3:])); T=trees(ars); tot=0; bads=0; ch=0; hard=0
    for d in T:
        s=Sys(d,ars,max(ars))
        if mode=="test":
            n,b=run(Emb(s),ars,K); tot+=n
            if b:
                bads+=1
                if bads<=int(6): print("BAD",d,show(s.ordinal()),n,len(b),b[:2])
        else:
            for lv in range(len({d[c][0] for c in range(len(ars))})):
                for how in ("m","poly"):
                    em=Emb(s,(lv,how))
                    if em.size==s.ordinal(): continue
                    ch+=1; n,b=run(em,ars,K); bads+=bool(b); hard+=any(e[-1] in ('order','arguments not increasing') for e in b)
                    if not b: print("NOT NOTICED",d,how,lv,show(s.ordinal()),show(em.size),n)
    print(mode,ars,"systems",len(T),"notations",tot,"claims too large",ch,"systems/claims with failure",bads,"(by a wrong order: %d)"%hard if mode!="test" else "")
