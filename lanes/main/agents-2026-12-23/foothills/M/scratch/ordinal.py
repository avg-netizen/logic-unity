# From the comparison table of a finite term system to the ordinal of its collapse.
# A system is a key tree (NOTE.md, section 10): each constructor has a key  p0, a1, p1, a2, p2, ..., ak, pk
# with a1..ak its argument places in order of priority and p0..pk numbers; terms are compared by their keys.
#   python3 ordinal.py list 2 2        all systems with these arities, with the ordinals
#   python3 ordinal.py check N 2 2 1   the same, and test the values on all pairs of the first N terms of each collapse
import sys, itertools, functools
# ---------- key trees
def trees(ars):
    """all systems: list of dicts constructor -> key [p0,a1,p1,...]"""
    def go(cs):          # cs: tuple of (constructor, read places in order)
        out=[]
        def gap(c,read,a): return sum(1 for r in read if r<a)
        def classes(rest):
            # ordered lists of classes; a class is a leaf or a set of constructors with next places in one gap
            if not rest: yield []; return
            for r in range(1,len(rest)+1):
                for sub in itertools.combinations(rest,r):
                    others=tuple(c for c in rest if c not in sub)
                    opts=[]
                    if r==1 and len(sub[0][1])==ars[sub[0][0]]: opts=[None]
                    elif all(len(rd)<ars[c] for c,rd in sub):
                        for ch in itertools.product(*[[a for a in range(ars[c]) if a not in rd] for c,rd in sub]):
                            if len({gap(c,rd,a) for (c,rd),a in zip(sub,ch)})==1: opts.append(ch)
                    if not opts: continue
                    for tail in classes(others):
                        for o in opts: yield [(sub,o)]+tail
        for cl in classes(cs):
            parts=[]
            for p,(sub,o) in enumerate(cl):
                if o is None: parts.append([{sub[0][0]:[p]}])
                else:
                    subs=go(tuple((c,rd+(a,)) for (c,rd),a in zip(sub,o)))
                    parts.append([{c:[p,a]+s[c] for (c,_),a in zip(sub,o)} for s in subs])
            for combo in itertools.product(*parts):
                d={}
                for x in combo: d.update(x)
                out.append(d)
        return out
    res={}
    for d in go(tuple((c,()) for c in range(len(ars)))):
        res.setdefault(table(d,ars),d)
    return list(res.values())
def keyof(d,c,args): k=d[c]; return tuple(args[k[i]] if i%2 else k[i] for i in range(len(k)))
def table(d,ars):
    n=len(ars); t=[]
    for s in range(n):
        for u in range(s,n):
            m=ars[s]+ars[u]
            for v in itertools.combinations(range(m),ars[s]):
                for w in itertools.combinations(range(m),ars[u]):
                    if (s,v)==(u,w): continue
                    pts=sorted(set(v)|set(w))
                    if pts!=list(range(len(pts))): continue
                    t.append(keyof(d,s,v)<keyof(d,u,w))
    return tuple(t)
# ---------- ordinals below the small Veblen ordinal, hash-consed.
# An ordinal is the number of a tuple of pairs (principal term, multiplicity), falling; a principal term is the number of
# a tuple of ordinals ph(a_n,...,a_0) without leading zero except the last place; ph(b) = omega^b.
OL=[()]; OI={():0}; PL=[]; PI={}
def mkO(t):
    if t not in OI: OI[t]=len(OL); OL.append(t)
    return OI[t]
def mkP(t):
    if t not in PI: PI[t]=len(PL); PL.append(t)
    return PI[t]
Z=0; ONE=mkP((Z,))
def nat(n): return mkO(((ONE,n),)) if n else Z
CP={}; CO={}
def cmpP(p,q):
    if p==q: return 0
    r=CP.get((p,q))
    if r is None: r=CP[p,q]=cmpP0(p,q); CP[q,p]=-r
    return r
def cmpP0(p,q):
    a,b=PL[p],PL[q]
    n=max(len(a),len(b)); A=(Z,)*(n-len(a))+a; B=(Z,)*(n-len(b))+b
    for i in range(n):
        c=cmpO(A[i],B[i])
        if c: break
    if c>0: return -cmpP0(q,p)
    y=mkO(((q,1),))
    return 1 if any(cmpO(x,y)>=0 for x in A[i+1:]) else -1
def cmpO(x,y):
    if x==y: return 0
    r=CO.get((x,y))
    if r is None: r=CO[x,y]=cmpO0(OL[x],OL[y]); CO[y,x]=-r
    return r
def cmpO0(x,y):
    for (p,m),(q,n) in zip(x,y):
        c=cmpP(p,q)
        if c: return c
        if m!=n: return 1 if m>n else -1
    return (len(x)>len(y))-(len(x)<len(y))
def add(x,y):
    X,Y=OL[x],OL[y]
    if not Y: return x
    q,n=Y[0]; h=[]; e=0
    for p,m in X:
        c=cmpP(p,q)
        if c>0: h.append((p,m))
        elif c==0: e=m
    return mkO(tuple(h)+((q,n+e),)+Y[1:])
def ph(*a):
    a=list(a)
    while len(a)>1 and a[0]==Z: a.pop(0)
    # ph(..,c,0,..,0,b) = b if b is one principal term with a greater head
    l=OL[a[-1]]
    if len(l)==1 and l[0][1]==1:
        b=PL[l[0][0]]; n=max(len(a),len(b)); A=[Z]*(n-len(a))+a; B=[Z]*(n-len(b))+list(b)
        for i in range(n-1):
            c=cmpO(A[i],B[i])
            if c:
                if c<0 and all(cmpO(x,a[-1])<0 for x in A[:-1]): return a[-1]
                break
    return mkO(((mkP(tuple(a)),1),))
def lg(p): t=PL[p]; return t[0] if len(t)==1 else mkO(((p,1),))
def mul(x,y):
    if x==Z or y==Z: return Z
    X=OL[x]; e=lg(X[0][0]); out=Z
    for p,m in OL[y]:
        if p!=ONE:
            q=OL[ph(add(e,lg(p)))][0][0]; out=add(out,mkO(((q,m),)))
        else: out=add(out,mkO(((X[0][0],X[0][1]*m),)+X[1:]))
    return out
def pw(x,n):
    r=nat(1)
    for _ in range(n): r=mul(r,x)
    return r
def om(x): return ph(x)
def show(x):
    X=OL[x]
    if not X: return "0"
    def s1(p):
        t=PL[p]
        if len(t)==1: return "1" if t[0]==Z else "w" if t[0]==nat(1) else "w^("+show(t[0])+")"
        if t==(nat(1),Z): return "e0"
        return "phi("+",".join(show(a) for a in t)+")"
    return "+".join(str(n) if p==ONE else s1(p)+("*%d"%n if n>1 else "") for p,n in X)
# ---------- the algorithm
class Sys:
    def __init__(self,d,ars,atoms):
        self.d,self.ars,self.atoms=d,ars,atoms
        n=len(ars); self.recs={}
        for c in range(n):
            pl=d[c][1::2]; r=[]; m=-1
            for j,a in enumerate(pl):
                if a>m: r.append(j); m=a
            self.recs[c]=r        # indices j (in priority order) of the records
        self.L=2*max(list(ars)+[1])+2
        self.K=10+4*n*n
        ops=sorted({d[c][0] for c in range(n)})
        st=("lin",0,atoms)        # lin a i ; for a = 0 the last entry counts atoms and constants
        self.state={}
        for p in ops:
            cs=[c for c in range(n) if d[c][0]==p]; m=max(len(self.recs[c]) for c in cs)
            self.state[p]=(st,m,self.poly(cs,m))
            st=self.after(st,m,self.poly(cs,m))
        self.final=st
    def poly(self,cs,m):
        """m = 1: some place is compared after the greatest one.  m = 2: with the first argument fixed, some place in the
        gap directly below the second greatest-so-far is compared after it."""
        for c in cs:
            pl=self.d[c][1::2]; r=self.recs[c]
            if m==1 and len(pl)>1: return True
            if m==2 and len(r)==2 and any(a>pl[0] for a in pl[r[1]+1:]): return True
        return False
    def after(self,st,m,poly):
        if st[0]=="lin":
            _,a,i=st
            if m==0: return ("lin",a,i+1)
            if m==1: return ("veb",(),a) if poly else ("lin",a+1,0)
            if m==2 and not poly: return ("veb",(1,),0)
            return ("veb",(1,)+(0,)*(m-1),0)
        _,b,i=st
        if m==0: return ("veb",b,i+1)
        b=(0,)*(m-len(b))+b
        return ("veb",b[:len(b)-m]+(b[len(b)-m]+1,)+(0,)*(m-1),0)
    def value_of_state(self,st):
        if st[0]=="lin":
            _,a,i=st
            return nat(i) if a==0 else mul(om(om(nat(a-1))),nat(i+1))
        _,b,i=st
        if not any(b): return om(om(nat(i)))
        return ph(*[nat(x) for x in b],nat(i))
    def ordinal(self): return self.value_of_state(self.final)
    def digits(self,U,ds):
        x=Z
        for j,q in enumerate(ds): x=add(x,mul(pw(U,self.L-1-j),q))
        return x
    def code(self,r,ds):
        U=add(r,nat(self.K)); return add(pw(U,self.L+2),self.digits(U,ds))
    def value(self,c,vals):
        """the bound for the term c(vals); vals increasing"""
        k=self.d[c]; st,m,poly=self.state[k[0]]
        if m==0: return self.value_of_state(st)
        pl=k[1::2]; con=k[2::2]; r=self.recs[c]; seg=[]
        for j,s in enumerate(r):
            e=r[j+1] if j+1<len(r) else len(pl)
            ds=[nat(con[s])]
            for q in range(s+1,e): ds+=[vals[pl[q]],nat(con[q])]
            seg.append((vals[pl[s]],ds))
        one=nat(1)
        if st[0]=="lin":
            _,a,i=st
            if m==1:
                if not poly:
                    x=add(add(nat(i),mul(nat(self.K),seg[0][0])),add(seg[0][1][0],one))
                else: x=add(add(nat(i),self.code(*seg[0])),one)
                return x if a==0 else mul(om(om(nat(a-1))),x)
            if m==2 and not poly:
                W=om(om(add(add(nat(a),self.code(*seg[0])),one)))
                if len(seg)==1: return W
                y,ds=seg[1]; U=add(seg[0][0],nat(self.K))
                return mul(W,add(mul(W,add(y,one)),self.digits(U,ds)))
            b,i=(0,)*m,0
        else:
            _,b,i=st
            if m==1 and not any(b): return om(om(add(add(nat(i),self.code(*seg[0])),one)))
            b=(0,)*(m-len(b))+b
        full=[nat(x) for x in b]+[nat(i)]       # places len(b)..0
        n=len(full); at=n-m                      # place of the first code (place m-1)
        out=full[:at]+[add(add(full[at],self.code(*seg[0])),one)]+[Z]*(n-at-1)
        for j in range(1,len(seg)): out[at+j]=add(self.code(*seg[j]),one)
        if out[-1]==Z: out[-1]=one
        return ph(*out)
# ---------- the collapse
class Col:
    def __init__(self,s,N):
        self.s=s; self.memo={}
        T=[("at",i) for i in range(s.atoms)]; val={("at",i):nat(i) for i in range(s.atoms)}
        size={t:1 for t in T}; cur=list(T); g=1
        while len(cur)<N and g<14:
            g+=1; new=[]
            srt=sorted(cur,key=functools.cmp_to_key(self.cmp))
            for c in range(len(s.ars)):
                for a in itertools.combinations(srt,s.ars[c]):
                    if 1+sum(size[x] for x in a)==g: new.append((c,a))
            for t in new: size[t]=g
            cur+=new[:max(0,N-len(cur))+0] if len(cur)+len(new)>3*N else new
        for t in cur:
            if t[0]!="at": self.val(val,t)
        self.terms=cur; self.val_=val
    def val(self,val,t):
        if t not in val: val[t]=self.s.value(t[0],[self.val(val,x) for x in t[1]])
        return val[t]
    def cmp(self,p,q):
        if p==q: return 0
        k=(p,q)
        if k in self.memo: return self.memo[k]
        if p[0]=="at" and q[0]=="at": r=-1 if p[1]<q[1] else 1
        elif p[0]=="at": r=-1
        elif q[0]=="at": r=1
        else:
            d=self.s.d; less=keycmp(self,keyof(d,p[0],p[1]),keyof(d,q[0],q[1]))
            if less<0: r=-1 if all(self.cmp(x,q)<0 for x in p[1]) else 1
            else: r=1 if all(self.cmp(x,p)<0 for x in q[1]) else -1
        self.memo[k]=r; self.memo[(q,p)]=-r
        return r
    def check(self):
        srt=sorted(self.terms,key=functools.cmp_to_key(self.cmp))
        bad=[(a,b) for a,b in zip(srt,srt[1:]) if cmpO(self.val_[a],self.val_[b])>=0]
        o=self.s.ordinal(); bad2=[a for a in srt if cmpO(self.val_[a],o)>=0]
        return len(srt),bad,bad2
def keycmp(col,a,b):
    for x,y in zip(a,b):
        if isinstance(x,int): c=(x>y)-(x<y)
        else: c=col.cmp(x,y)
        if c: return c
    raise ValueError
if __name__=="__main__":
    mode=sys.argv[1]; rest=list(map(int,sys.argv[2:]))
    if mode=="check": N,ars=rest[0],rest[1:]
    else: N,ars=0,rest
    atoms=max(ars+[1]); import collections
    cnt=collections.Counter(); tot=0; badn=0; sys_=trees(ars)
    for d in sys_:
        s=Sys(d,ars,atoms); o=show(s.ordinal()); cnt[o]+=1
        if mode=="check":
            n,b1,b2=Col(s,N).check(); tot+=n
            if b1 or b2: badn+=1; print("BAD",d,o,b1[:2],b2[:2])
        elif len(sys_)<=30: print(d,o)
    print("arities",ars,"systems",len(sys_),"terms tested",tot,"bad systems",badn)
    for o,n in sorted(cnt.items(),key=lambda x:x[0]): print("   ",n,o)
