#!/usr/bin/env python3
"""wit.py: third witness for sections 8 and 9, on the 130 sources of audit-mixed and the 120 of audit-finite-1 (where tidy changes something), with the clauses of the modules (audit-finite-1/scratch/clauses.py).
(8a) tid u == u; HP(cp 0 p), HP(tid ..); Rd(tid u); (U): == and reduced => equal; (8) cp 0 (can p) = tid (cp 0 p); (DIG)+(S4) sm E (rd |E| (digs |E| i s)) = s, also with i > 0 and more kids than terms.
Then the three simplifications of finite-scripts, for arbitrary (also unsorted) sums of x: sum(process i x Z) = sum x (.) cnf Z if Z has only base letters i; sum(app x Z) = sum x (+) sum Z; (+) associative."""
import sys,os,random
S=os.path.dirname(os.path.abspath(__file__));F=os.path.join(S,'../../audit-finite-1/scratch')
sys.path.insert(0,F);sys.argv=['extra.py','none']
g={'__name__':'x'};exec(open(os.path.join(F,'extra.py')).read().split("if mode=='gen':")[0],g)
c=g['c'];T=c.T
from functools import lru_cache
hd,tl,t1,t2,t3,cE,cC,cN,op,xp,ato,mv,tm,cons=(getattr(c,k) for k in 'hd tl t1 t2 t3 cE cC cN op xp ato mv tm cons'.split())
@lru_cache(None)
def NF(x):
    if x==0: return True
    return hd(tl(x))>=1 and NF(hd(x)) and NF(tl(tl(x))) and (tl(tl(x))==0 or cN(hd(tl(tl(x))),hd(x))<0)
def Go(x): return x==0 or (NF(xp(x)) and (tl(x)==0 or c.ST(tl(x),x)<=0) and Go(tl(x)))
@lru_cache(None)
def HP(i,u): return u==0 or (i<=hd(u) and HP(hd(u),t1(u)) and HP(hd(u),t2(u)) and HS(hd(u),t3(u)) and Go(t3(u)))
def HS(j,s): return s==0 or (op(s)!=0 and HP(j,ato(s)) and HS(j,tl(s)))
@lru_cache(None)
def Rd(u): return u==0 or (cE(u,t2(u))!=0 and cE(u,c.ldg(t3(u)))!=0 and Rd(t1(u)) and Rd(t2(u)) and Rs(t3(u)))
def Rs(s): return s==0 or ((op(s)==0 or Rd(ato(s))) and Rs(tl(s)))
A=list(T['ALL'])+list(g['A']);C=[c.km(p) for p in A];U=[c.cp(0,x) for x in C];D=[c.tid(u) for u in U]
def out(n,l): l=list(l);print(f'{n}: {len(l)} cases, {sum(not x for x in l)} failures')
print('sources',len(A),'; tidy changes',sum(d!=u for d,u in zip(D,U)),'; not reduced before tidy',sum(not Rd(u) for u in U))
out('(8a)',(cE(d,u)==0 for d,u in zip(D,U)))
out('HP of the value, HP of its tidy form',(HP(0,u) and HP(0,d) for d,u in zip(D,U)))
out('tidy is reduced',map(Rd,D))
q=[(i,j) for i in range(len(A)) for j in range(i) if cE(U[i],U[j])==0]
print('equivalent pairs',len(q),', with different values',sum(U[i]!=U[j] for i,j in q))
out('(U) on them',(D[i]==D[j] for i,j in q))
out('not equivalent => tidy forms differ',(D[i]!=D[j] for i in range(len(A)) for j in range(i) if cE(U[i],U[j])!=0))
out('(8) cp 0 (can p) = tid (cp 0 p)',(c.cp(0,c.can(x))==d for x,d in zip(C,D)))
out('can (can p) = can p',(c.can(c.can(x))==c.can(x) for x in C))
sums=set()
def col(u):
    if u==0: return
    if t3(u)!=0: sums.add(t3(u))
    col(t1(u));col(t2(u));s=t3(u)
    while s!=0:
        if op(s)!=0: col(ato(s))
        s=tl(s)
for u in U+D: col(u)
def atoms(s): return [] if s==0 else [ato(s)]+atoms(tl(s))
def lst(l):
    r=0
    for x in reversed(l): r=cons(x,r)
    return r
def dg(s,a,b): E=lst([0]*a+atoms(s)+[0]*b);n=c.leng(E);return c.sm(E,c.rd(n,c.digs(n,a,s)))==s
print('sorted sums',len(sums),', longest',max(c.leng(s) for s in sums));out('(DIG)+(S4)',(dg(s,a,b) for s in sums for a in range(3) for b in range(2)))
# the simplifications, random scripts
r=random.Random(9);at=sorted({x for u in D for x in [u]},key=str)[:6];E=lst(at)
def scr(n,L):
    k=r.random()
    if n==0 or k<.2: return r.choice([0,c.say(r.choice(L)),c.say(r.choice(L))])
    return c.seq(scr(n-1,L),scr(n-1,L)) if k<.65 else c.loop(scr(n-1,L),scr(n-2 if n>1 else 0,[0,1,7]))
def app(x,Z): return c.proc(10**9,x,Z)
X=[scr(4,range(8)) for _ in range(3000)];Z1=[scr(4,[5]) for _ in range(3000)];Z2=[scr(4,range(8)) for _ in range(3000)]
out('1. sum(process 5 x Z), Z only with 5',(c.sm(E,c.proc(5,x,z))==c.smul(c.sm(E,x),c.cf(z)) for x,z in zip(X,Z1)))
out('2. sum(app x Z)',(c.sm(E,app(x,z))==c.sadd(c.sm(E,x),c.sm(E,z)) for x,z in zip(X,Z2)))
def rs():
    s=0
    for _ in range(r.randint(0,4)): s=tm(r.choice([0]+[c.suc(a) for a in at]),c.cf(scr(3,[0])),s)
    return s
W=[(rs(),rs(),rs()) for _ in range(20000)]
print('of the random sums not sorted',sum(not Go(x) for x,_,_ in W))
out('(+) associative, sums not sorted',(c.sadd(c.sadd(x,y),z)==c.sadd(x,c.sadd(y,z)) for x,y,z in W))
out('3. sorted: first term (+) rest = sum',(c.sadd(tm(op(s),xp(s),0),tl(s))==s for s in sums))
