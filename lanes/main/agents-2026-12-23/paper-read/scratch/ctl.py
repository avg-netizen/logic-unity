# Controls: false variants of lemmas must be refuted by the same kind of test. And 12.11 on its own.
import sys,random
sys.path.insert(0,sys.argv[1]); from defs import *
r=random.Random(3); sN=[O,O,ONE,(O,2,O),om(ONE)]
def rx(d): return S if d==0 or r.random()<.25 else (r.randint(0,2),rx(d-1),rx(d-1),rs(d-1))
def rs(d): return tuple((None if r.random()<.2 else rx(d),r.choice(sN)) for _ in range(r.choice([0,1,1,2,3])))
E=[rx(2) for _ in range(1500)]; Q=[rs(1) for _ in range(300)]; c={}
def bad(n,b): c.setdefault(n,[0,0]); c[n][0]+=1; c[n][1]+=not b
for _ in range(60000):
    u,v=r.choice(E),r.choice(E); x,x1,y,y1=(r.choice(Q) for _ in '1234')
    if cmpE(u,v)==0: bad('12.3 without "reduced"',u==v)
    if u!=S: bad('8.3 with "< v" for value equiv',s1(u,v)!=0 or cmpE(u,v)<0)
    bad('9.4 without "y sorted"',cS(y,sad(x,y))<=0)
    if cS(x,x1)<=0 and cS(y,y1)<=0: bad('9.5 without "y sorted"',cS(sad(x,y),sad(x1,y1))<=0)
    if x and x[1:]: bad('9.1 without "sorted"',cS(x[1:],x)<0)
    if u!=S and v!=S and u[0]<=v[0] and cmpE(u[1],v[1])<=0 and cS(u[3],v[3])<=0: bad('8.6 without q <= q\'',cmpE(u,v)<=0)
P=[S,M(S,S,[],[]),M(S,S,[S],[0]),M(S,S,[S],[0,1]),R(M(S,S,[S],[0]))]
for p in P:
    for q in P:
        if emb(sh(q),sh(p)): bad('10.8 the wrong way round',cmpE(ev(p,0),ev(q,0))<=0)
n=0
for _ in range(20000):
    d=r.randint(1,4); En=sorted([rx(1) for _ in range(d)],key=__import__('functools').cmp_to_key(cmpE),reverse=True)
    i=r.randint(0,d); s=tuple((e,r.choice(sN)) for e in En[i:i+r.randint(0,d)])
    if srt(s): n+=1; w=digits(d,i,s); assert scoped(w,d) and sm(En,read(d,w))==s
print('12.11:',n,'cases, no exception')
for k,(a,b) in c.items(): print('%-34s %6d cases, %5d counterexamples'%(k,a,b))
# 10.6 and 10.7 on trees in Ex and Am, built directly
def ex(d):
    if d==0 or r.random()<.25: return r.choice(A[:2])
    while True:
        x,y=ex(d-1),ex(d-1); i=r.randint(0,1)
        if i==0 or lv(x): return B(i,x,y,A[0])
def am(d):
    if d==0 or r.random()<.2: return r.choice(A[:3])
    i=r.randint(0,3)
    if i==0: return B(0,am(d-1),am(d-1),A[0])
    if i==1:
        x=am(d-1); return B(1,x,ex(d-1),A[0]) if lv(x) else x
    return B(2,src(d-1),src(d-1),am(d-1)) if i==2 else B(3,A[0],A[0],src(d-1))
def src(d): return A[2] if d==0 or r.random()<.3 else B(2,src(d-1),src(d-1),am(d-1)) if r.random()<.6 else B(3,A[0],A[0],src(d-1))
X=[ex(r.randint(0,4)) for _ in range(3000)]; Y=[am(r.randint(0,4)) for _ in range(3000)]; a=b=0
for _ in range(400000):
    x,y=r.choice(X),r.choice(X)
    if emb(x,y): a+=1; assert Ex(x) and Ex(y) and nc(ord_(x),ord_(y))<=0
    x,y=r.choice(Y),r.choice(Y)
    if emb(x,y): b+=1; assert Am(x) and Am(y) and all(cS(val(n,x),val(n,y))<=0 for n in (0,1,2))
print('10.6:',a,'embeddings (%d different trees), 10.7:'%len(set(X)),b,'embeddings (%d different trees), no exception'%len(set(Y)))
