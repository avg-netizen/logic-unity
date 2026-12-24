#!/usr/bin/env python3
"""clauses.py: the clauses of RoadWeakBaseFin{Tree,Cmp,Nota,Script,Source,Canon} (as proved in every model), transcribed on codes and evaluated in the standard model.
Part 1 (codes as pairs of pairs): the 130 sources of audit-mixed/scratch/sec2.py, written from the text of PROOF.md; compare cp, sh, tid, can, cE, Emb with the values there.
Part 2 (real numbers, cons x y = (x+y)^2+x+1): cE and cC on ALL numbers below a bound: total preorder, and different numbers that are equivalent.
python3 clauses.py [bound]"""
import sys,os,functools,itertools
from math import isqrt
N=int(sys.argv[1]) if len(sys.argv)>1 else 120
sys.argv=['sec2.py','none']
sys.setrecursionlimit(1000000)
S=os.path.dirname(os.path.abspath(__file__))
src2=open(os.path.join(S,'../../audit-mixed/scratch/sec2.py')).read().split("if sys.argv[1]=='gen':")[0]
T={'__file__':os.path.join(S,'../../audit-mixed/scratch/sec2.py')};exec(src2,T)
NUM=False
def cons(x,y): return (x+y)**2+x+1 if NUM else (x,y)
def parts(c):
    if NUM:
        if c==0: return 0,0
        s=isqrt(c-1);x=c-1-s*s
        return (x,s-x) if x<=s else (0,0)      # fst, snd are 0 for a number that is no pair
    if c==0: return 0,0
    assert isinstance(c,tuple),c
    return c
hd=lambda c:parts(c)[0]
tl=lambda c:parts(c)[1]
pd=lambda x:max(x-1,0)
cache=lambda f:functools.lru_cache(None)(f)
sel=lambda r,a,b,c:a if r<0 else b if r==0 else c
t1=lambda t:hd(tl(t)); t2=lambda t:hd(tl(tl(t))); t3=lambda t:tl(tl(tl(t)))
# atoms o = a+1: a is a code, so in the pair form the successor is a marked pair
suc=lambda a:a+1 if NUM else ('S',a)
def pdo(o): return pd(o) if NUM else (0 if o==0 else o[1])
atom=lambda i:cons(0,i)
node=lambda j,x,y,z:cons(j+1,cons(x,cons(y,z)))
@cache
def Emb(s,t):   # emb_atom, emb_node
    if hd(t)==0: return s==t
    return any(Emb(s,f(t)) for f in (t1,t2,t3)) or (hd(s)==hd(t) and all(Emb(f(s),f(t)) for f in (t1,t2,t3)))
@cache
def cN(a,b):
    if a==0: return 0 if b==0 else -1
    if b==0: return 1
    x,y=hd(tl(a)),hd(tl(b))
    return sel(cN(hd(a),hd(b)),-1,sel((x>y)-(x<y),-1,cN(tl(tl(a)),tl(tl(b))),1),1)
mv=lambda n,p,q,c:cons(n,cons(p,cons(q,c)))
tm=lambda o,e,s:cons(cons(o,e),s)
op=lambda c:hd(hd(c)); xp=lambda c:tl(hd(c)); ato=lambda c:pdo(op(c))
def S3(u,x): return -1 if t3(u)==0 or op(t3(u))==0 else sel(cE(ato(t3(u)),x),-1,(0 if xp(t3(u))==0 and tl(t3(u))==0 else 1),1)
def S2(u,x): return sel(cE(t2(u),x),S3(u,x),(0 if t3(u)==0 else 1),1)
def S1(u,x): return sel(cE(t1(u),x),S2(u,x),1,1)
SE_TEXT=None
@cache
def cE(u,v):
    if u==0: return 0 if v==0 else -1
    if v==0: return 1
    n,m=hd(u),hd(v)
    return sel((n>m)-(n<m),S1(u,v),sel(cE(t1(u),t1(v)),S2(u,v),sel(cE(t2(u),t2(v)),S3(u,v),cC(t3(u),t3(v)),-S3(v,u)),-S2(v,u)),-S1(v,u))
def ST(c,d):
    if op(c)==0: return cN(xp(c),xp(d)) if op(d)==0 else -1
    return 1 if op(d)==0 else sel(cE(ato(c),ato(d)),-1,cN(xp(c),xp(d)),1)
@cache
def cC(c,d):
    if c==0: return 0 if d==0 else -1
    if d==0: return 1
    return sel(ST(c,d),-1,cC(tl(c),tl(d)),1)
om=lambda e,n,r:cons(e,cons(n+1,r)); ex=hd; co=lambda x:pd(hd(tl(x))); re_=lambda x:tl(tl(x))
def ins(e,n,x): return om(e,n,0) if x==0 else sel(cN(e,ex(x)),x,om(e,n+co(x)+1,re_(x)),om(e,n,x))
def ad(a,b): return b if a==0 else ins(ex(a),co(a),ad(re_(a),b))
def mp(a,f): return 0 if a==0 else a if f==0 else om(ad(ex(a),f),0,0)
def app(l,k): return k if l==0 else cons(hd(l),app(tl(l),k))
def nth(l,i): return 0 if l==0 else hd(l) if i==0 else nth(tl(l),i-1)
def leng(l): return 0 if l==0 else leng(tl(l))+1
def son(x,y): return y if x==0 else y if ST(x,y)<0 else cons(hd(x),son(tl(x),y))
sadd=lambda x,y:x if y==0 else son(x,y)
smul=lambda x,f:0 if x==0 else x if f==0 else tm(op(x),ad(xp(x),f),0)
say=lambda p:cons(0,p); seq=lambda s,t:cons(1,cons(s,t)); loop=lambda s,a:cons(2,cons(s,a))
pa=lambda t:hd(tl(t)); pb=lambda t:tl(tl(t))
def scr(t,z,a,b,c): return z() if t==0 else a() if hd(t)==0 else b() if hd(t)==1 else c()
def lv(t): return scr(t,lambda:0,lambda:1,lambda:lv(pb(t)) if lv(pa(t))==0 else lv(pa(t)),lambda:lv(pa(t)))
def sle(i,t,eq): return scr(t,lambda:0,lambda:t if (tl(t)==i)==eq else 0,lambda:seq(sle(i,pa(t),eq),sle(i,pb(t),eq)),lambda:loop(sle(i,pa(t),eq),pb(t)))
sl=lambda i,t:sle(i,t,True); sn=lambda i,t:sle(i,t,False)
def cf(t): return scr(t,lambda:0,lambda:om(0,0,0),lambda:ad(cf(pa(t)),cf(pb(t))),lambda:mp(cf(pa(t)),cf(pb(t))))
def items(t): return scr(t,lambda:0,lambda:cons(t,0),lambda:app(items(pb(t)),items(pa(t))),lambda:items(pa(t)) if lv(pb(t))==0 else cons(t,0))
def stp(i,x,u): return scr(u,lambda:x,lambda:loop(x,say(0)) if tl(u)==i else seq(x,u),lambda:x,lambda:seq(x,loop(sn(i,pa(u)),pb(u))) if lv(sl(i,pa(u)))==0 else loop(seq(x,sn(i,pa(u))),loop(sl(i,pa(u)),pb(u))))
def fold(i,x,l): return x if l==0 else stp(i,fold(i,x,tl(l)),hd(l))
proc=lambda i,x,t:fold(i,x,items(t))
def rd(i,w): return 0 if w==0 else proc(i,say(hd(w)),rd(i+1,tl(w)))
def sm(E,t): return scr(t,lambda:0,lambda:tm(suc(nth(E,tl(t))),0,0) if tl(t)<leng(E) else tm(0,0,0),lambda:sadd(sm(E,pa(t)),sm(E,pb(t))),lambda:smul(sm(E,pa(t)),cf(pb(t))))
def sA(T_,t): return scr(t,lambda:atom(0),lambda:nth(T_,tl(t)) if tl(t)<leng(T_) else atom(1),lambda:node(0,sA(T_,pa(t)),sA(T_,pb(t)),atom(0)),lambda:atom(0) if lv(pa(t))==0 else node(1,sA(T_,pa(t)),sA(0,pb(t)),atom(0)))
rai=lambda t:cons(0,t); mov=lambda p,q,K,w:cons(1,cons(p,cons(q,cons(K,w))))
mp1=lambda x:hd(tl(x)); mp2=lambda x:hd(tl(tl(x))); mpk=lambda x:hd(tl(tl(tl(x)))); mpw=lambda x:tl(tl(tl(tl(x))))
def cp(n,x): return 0 if x==0 else cp(n+1,tl(x)) if hd(x)==0 else mv(n,cp(n,mp1(x)),cp(n,mp2(x)),sm(cpl(n,mpk(x)),rd(leng(mpk(x)),mpw(x))))
def cpl(n,l): return 0 if l==0 else cons(cp(n,hd(l)),cpl(n,tl(l)))
def shp(x): return atom(2) if x==0 else node(3,atom(0),atom(0),shp(tl(x))) if hd(x)==0 else node(2,shp(mp1(x)),shp(mp2(x)),sA(shl(mpk(x)),rd(leng(mpk(x)),mpw(x))))
def shl(l): return 0 if l==0 else cons(shp(hd(l)),shl(tl(l)))
mns=lambda j,i:j-i if i<=j else 0
def wmap(f,w): return 0 if w==0 else cons(f(hd(w)),wmap(f,tl(w)))
wsh=lambda a,n,w:wmap(lambda x:x if x<a else x+n,w)
whi=lambda w:wmap(lambda a:3 if a==0 else 4+mns(a,3),w)
wtg=lambda d,w:wmap(lambda a:d if a<3 else d+1+mns(a,3),w)
wjoin=lambda a,w,z:app(w,wsh(a,leng(w),z))
def cps(w,k): return 0 if k==0 else wjoin(3,cps(w,k-1),w)
def pwW(x): return 0 if x==0 else wjoin(3,cps(cons(0,whi(pwW(ex(x)))),co(x)+1),pwW(re_(x)))
dig=lambda d,i,f:cons(i,wtg(d,pwW(f)))
def digs(d,i,s): return 0 if s==0 else wjoin(d,dig(d,i,xp(s)),digs(d,i+1,tl(s)))
ldg=lambda s:0 if s==0 or op(s)==0 else ato(s)
def clp(n,p,q,c):
    w=mv(n,p,q,c); r=sel(cE(w,ldg(c)),w,ldg(c),w)
    return sel(cE(w,q),r,q,r)
def tid(u): return 0 if u==0 else clp(hd(u),tid(t1(u)),tid(t2(u)),tidl(t3(u)))
def tidl(s): return 0 if s==0 else tm(0 if op(s)==0 else suc(tid(ato(s))),xp(s),tidl(tl(s)))
def rais(p,k): return p if k==0 else rai(rais(p,k-1))
def rea(i,u): return 0 if u==0 else rais(mov(rea(hd(u),t1(u)),rea(hd(u),t2(u)),real(hd(u),t3(u)),digs(leng(t3(u)),0,t3(u))),mns(hd(u),i))
def real(i,s): return 0 if s==0 else cons(0 if op(s)==0 else rea(i,ato(s)),real(i,tl(s)))
can=lambda p:rea(0,tid(cp(0,p)))
# coding of the objects of sec2.py
def lst(f,l):
    r=0
    for x in reversed(l): r=cons(f(x),r)
    return r
def kz(a): return 0 if not a else om(kz(a[0][0]),a[0][1]-1,kz(a[1:]))
def ks(c): return 0 if not c else tm(0 if c[0][0] is None else suc(ke(c[0][0])),kz(c[0][1]),ks(c[1:]))
def ke(u): return 0 if u==0 else mv(u[0],ke(u[1]),ke(u[2]),ks(u[3]))
def km(p): return 0 if p=='s' else rai(km(p[1])) if p[0]=='r' else mov(km(p[1]),km(p[2]),lst(km,p[3]),lst(int,p[4]))
def kt(t): return atom(t[1]) if t[0]=='a' else node(t[1],*map(kt,t[2:]))
if __name__=='__main__':
    A=T['ALL'];C=[km(p) for p in A];X=[T['comp'](p,0) for p in A];U=[cp(0,c) for c in C]
    print('sources',len(A))
    print('cp  differences',sum(ke(x)!=u for x,u in zip(X,U)))
    print('cp at stage 3',sum(ke(T['comp'](p,3))!=cp(3,c) for p,c in zip(A,C)))
    print('sh  differences',sum(kt(T['shp'](p))!=shp(c) for p,c in zip(A,C)))
    print('tid differences',sum(ke(T['tidy'](x))!=tid(u) for x,u in zip(X,U)),'; tidy changes',sum(tid(u)!=u for u in U))
    print('can differences',sum(km(T['canon'](p))!=can(c) for p,c in zip(A,C)))
    print('cE  differences',sum(T['ecmp'](x,y)!=cE(u,v) for x,u in zip(X,U) for y,v in zip(X,U)),'of',len(A)**2)
    H=[shp(c) for c in C];G=[T['shp'](p) for p in A]
    print('Emb differences',sum(T['emb'](x,y)!=Emb(u,v) for x,u in zip(G,H) for y,v in zip(G,H)),'of',len(A)**2)
    cE.cache_clear();cC.cache_clear();cN.cache_clear();NUM=True
    R=range(N)
    for name,f in (('cE',cE),('cC',cC),('cN',cN)):
        M=[[f(a,b) for b in R] for a in R]
        sw=sum(M[a][b]!=-M[b][a] for a in R for b in R)
        tr=sum(M[a][b]<=0 and M[b][c]<=0 and M[a][c]!=min(M[a][b],M[b][c]) for a in R for b in R for c in R)
        eq=[(a,b) for a in R for b in R if a<b and M[a][b]==0]
        print(name,'on all numbers <',N,': swap fails',sw,', transitivity fails',tr,', different but equivalent pairs',len(eq),eq[:4])
