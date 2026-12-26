# Infinitely many levels (NOTE.md, section 11). Constructors are pairs (level l, kind), l an ordinal; F = smaller argument
# first, L = greater first; terms are compared by level, then as in the kind.
#   python3 levels.py upper N     conditions (i), (ii) for the bounds, arbitrary ordinals as levels and arguments
#   python3 levels.py lower K     increasing map from all notations with <= K signs into the collapse (as in embed.py)
import sys, random
from ordinal import *
import ordtest, embed
random.seed(2)
n1=nat(1); w=om(n1); G0=ph(n1,Z,Z)
def lcode(x,y): return add(mul(y,y),add(x,n1))
def split(l):   # l = limit + n
    X=OL[l]
    if X and X[-1][0]==ONE: return mkO(X[:-1]),X[-1][1]
    return l,0
# name, kind of level l, number of levels, bound, claimed size
def allF(l): return "F"
def valF(l,x,y): return ph(l,add(x,n1),add(y,n1))
def allL(l): return "L"
def valL(l,x,y): return ph(l,lcode(x,y))
def half(l): lim,n=split(l); return add(lim,nat(n//2)),n%2
def alt(l): return "L" if half(l)[1] else "F"            # F, L, F, L, ...
def valA(l,x,y):
    h,odd=half(l)
    return ph(add(h,n1),Z,lcode(x,y)) if odd else ph(h,add(x,n1),add(y,n1))
def LF(a):                                                # a levels L, then one F on top
    kind=lambda l:"F" if l==a else "L"
    val=lambda l,x,y: ph(add(add(a,x),n1),add(y,n1)) if l==a else ph(l,lcode(x,y))
    return kind,val
e0=ph(n1,Z); G1=ph(n1,Z,n1)
S=[]
for a in (w,add(mul(w,w),nat(3)),om(w),e0,G0): S.append(("F^a a="+show(a),allF,a,valF,ph(a,Z,Z)))
for a in (w,om(w),e0,ph(nat(2),Z)): S.append(("L^a a="+show(a),allL,a,valL,ph(a,Z)))
S.append(("L^a a=G0",allL,G0,valL,G0))
for a in (w,mul(w,w)): S.append(("(FL)^a a="+show(a),alt,a,valA,ph(a,Z,Z)))
for a,t in ((w,G0),(e0,G0),(G0,G1),(add(G0,w),G1)): S.append(("L^a F a="+show(a),LF(a)[0],add(a,n1),LF(a)[1],t))
S.append(("CONTROL: L^a F a=G0 with size G0",LF(G0)[0],add(G0,n1),LF(G0)[1],G0))
S.append(("CONTROL: F^w with size phi(5,0,0)",allF,w,valF,ph(nat(5),Z,Z)))
def lt_key(kind,p,q):
    (l,x,y),(m,u,v)=p,q
    if l!=m: return cmpO(l,m)<0
    a,b=((x,y),(u,v)) if kind(l)=="F" else ((y,x),(v,u))
    return cmpO(a[0],b[0])<0 or a[0]==b[0] and cmpO(a[1],b[1])<0
if __name__=="__main__" and sys.argv[1]=="upper":
    N=int(sys.argv[2])
    for name,kind,a,val,top in S:
        P=ordtest.pool(top); Lv=ordtest.pool(a) if a!=w else [nat(i) for i in range(12)]
        if name.startswith(("L^a F","CONTROL: L^a F")): Lv+=[lsub for lsub in [mkO(OL[a][:-1])+0]] if False else []
        topl=[l for l in Lv if kind(l)=="F"] if "L^a F" in name else []
        bad=used=0; ex=None
        base=split(a)[0] if "L^a F" in name else None
        def T():
            i,j=sorted(random.sample(range(len(P) if random.random()<.5 else min(12,len(P))),2))
            l=random.choice(Lv)
            if "L^a F" in name and random.random()<.4:
                l=[x for x in (w,e0,G0,add(G0,w)) if kind(x)=="F"][0]
            return (l,P[i],P[j])
        for _ in range(N):
            p,q=T(),T()
            if random.random()<.5: q=(p[0],)+q[1:]
            if random.random()<.3 and cmpO(p[1],q[2])<0: q=(q[0],p[1],q[2])
            if p==q: continue
            if not lt_key(kind,p,q): p,q=q,p
            vp,vq=val(*p),val(*q)
            if cmpO(q[2],vq)>=0 or cmpO(vp,top)>=0 or cmpO(vq,top)>=0: bad+=1; ex=ex or (p,q); continue
            if cmpO(p[2],vq)<0:
                used+=1
                if cmpO(vp,vq)>=0: bad+=1; ex=ex or (p,q)
        print("%-36s size %-22s pairs %6d failures %d"%(name,show(top),used,bad), [tuple(show(z) for z in t) for t in ex] if ex else "")
elif __name__=="__main__":
    K=int(sys.argv[2])
    # finitely many of the levels are enough for notations that only name these levels
    for label,lv,kinds,top in (("F^(w+3), levels 0 1 2 3 w w+1 w+2",[Z,n1,nat(2),nat(3),w,add(w,n1),add(w,nat(2))],"FFFFFFF",ph(add(w,nat(3)),Z,Z)),
        ("F^(e0+1), levels 0 1 2 w e0",[Z,n1,nat(2),w,e0],"FFFFF",ph(add(e0,n1),Z,Z)),
        ("L^(w+2), levels 0 1 2 3 w w+1",[Z,n1,nat(2),nat(3),w,add(w,n1)],"LLLLLL",ph(add(w,nat(2)),Z)),
        ("CONTROL: F^(w+3) claimed at L-levels",[Z,n1,nat(2),nat(3),w,add(w,n1),add(w,nat(2))],"LLLLLLL",ph(add(w,nat(3)),Z,Z))):
        d={i:[i,0,0,1,0] if k=="F" else [i,1,0,0,0] for i,k in enumerate(kinds)}
        s=Sys(d,[2]*len(lv),2); em=embed.Emb(s)
        # beta of the providers: the level itself
        em.prov=[(c,(lv[c],),2 if len(label) and ("F^" in label) else 1,0) for c in range(1,len(lv))]
        if "F^" in label and kinds[0]=="F": em.prov=[(c,(lv[c],),2,0) for c in range(1,len(lv))]
        def match(wv,em=em):
            for c,b,m,sh in reversed(em.prov):
                v=(Z,)*max(0,1+m-len(wv))+tuple(wv); hd=v[:len(v)-m]
                if hd[-1]==b[0] and all(h==Z for h in hd[:-1]): return c,v[len(v)-m:],m,sh
            return None
        em.match=match; em.size=top; em.st=("veb",(9,9),9)
        col=Col.__new__(Col); col.s=s; col.memo={}; em.col=col
        prev=None; n=skip=bad=0; ex=None
        for x in embed.notations(K,top,3):
            try: t=em.e(x)
            except embed.NoTerm as e:
                if "no term" in str(e): skip+=1
                else: bad+=1; ex=ex or (show(x),str(e))
                continue
            n+=1
            if prev and col.cmp(prev[1],t)>=0: bad+=1; ex=ex or (show(prev[0]),show(x))
            prev=(x,t)
        print(label,"size",show(top),"notations",n,"naming other levels",skip,"failures",bad,ex or "")
