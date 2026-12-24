import sys,random,itertools,time
sys.path.insert(0,sys.argv[1]); from defs import *
rnd=random.Random(5); C={}; T0=time.time()
def ok(n,b,*x):
    if n not in C: print('%6.0f s  first case of %s'%(time.time()-T0,n),flush=True)
    C[n]=C.get(n,0)+1
    if not b: print('FAIL',n,*x); sys.exit(1)
s=S; M_=lambda K,w:M(s,s,K,w)
tab=[(M_([],[]),0,24,0),(M_([s],[0]),0,45,0),(M_([s],[0,1]),0,46,M_([s,s],[0,2])),(M_([s],[0,0]),M_([s,s],[0,1]),66,M_([s,s],[0,1])),
 (M_([s,s],[0,1,2]),M_([s],[0,1]),46,M_([s,s],[0,2])),(M(s,R(M_([s],[0])),[],[]),R(M_([s],[0])),57,R(M_([s],[0])))]
for p,c,n,q in tab:
    c=c or p;q=q or p; U=prt(p); ok('5.6 canon',canon(p)==c); ok('5.6 rows',len(U)==n,len(U)); ok('5.6 parse',parse(U)==q,parse(U))
X=[(3,4,9,10,1),(0,1,2,9,10,11,3),(3,4,9,11,12,2),(0,1,2,9,12,13,3),(3,4,9,11,13,14,3),(0,1,2,9,14,15,3),(0,1,2,13,15,16,3),(13,15,16,17,1),(13,15,16,17,18,2),(16,17,18,19,1),(0,1,2,17,19,20,3),(0,1,2,11,20,21,3),(11,20,21,22,1),(11,20,21,22,23,2),(21,22,23,24,1),(0,1,2,22,24,25,3)]
ok('5.6 print',prt(M_([],[]))[8:]==tuple((x[:-1],x[-1]) for x in X))
def rn(d):
    if d==0 or rnd.random()<.35: return O
    return add((rn(d-1),rnd.randint(1,2),O),rn(d-1))
Ns=[rn(3) for _ in range(500)]
for _ in range(60000):
    a,b,c=(rnd.choice(Ns) for _ in '123'); le=lambda x,y:nc(x,y)<=0
    ok('7.1',nc(a,b)==-nc(b,a) and not(le(a,b) and le(b,c) and not le(a,c)))
    ok('7.2',nf(add(a,b)) and nf(mul(a,b)) and add(add(a,b),c)==add(a,add(b,c)) and add(a,O)==a)
    ok('7.3',le(b,add(a,b)) and le(a,add(a,b)) and (b==O or nc(a,add(a,b))<0))
    if le(a,b): ok('7.3 mon',le(add(c,a),add(c,b)) and le(add(a,c),add(b,c)))
    ok('7.4',mul(mul(a,b),c)==mul(a,add(b,c)) and mul(ONE,b)==om(b) and om(add(a,b))==mul(om(a),b) and le(a,mul(a,b)) and nc(a,om(a))<0 and (a==O or le(om(b),mul(a,b))))
    d=rnd.choice(Ns)
    if le(a,b) and le(c,d): ok('7.4 mon',le(mul(a,c),mul(b,d)))
sN=[O,O,O,ONE,ONE,(O,2,O),om(ONE)]
# all expressions, sums not necessarily sorted
def rx(d):
    if d==0 or rnd.random()<.25: return S
    return (rnd.randint(0,2),rx(d-1),rx(d-1),rs(d-1))
def rs(d): return tuple((None if rnd.random()<.2 else rx(d),rnd.choice(sN)) for _ in range(rnd.choice([0,1,1,2,3])))
P1=[S]
small=[()]+[((o,e),) for o in(None,S) for e in(O,ONE)]
L1=[S]+[(n,S,S,c) for n in(0,1) for c in small]
sm2=small+[((o,O),) for o in L1[1:]]+[((L1[2],ONE),),((S,O),(S,O)),((L1[1],O),(S,O))]
L2=L1+[(n,p,q,c) for n in(0,1) for p in L1[:5] for q in L1 for c in sm2]
L2=list(dict.fromkeys(L2)); Es=L2+[rx(3) for _ in range(3000)]
def tri(u,v,w):
    a,b,c=cmpE(u,v),cmpE(v,w),cmpE(u,w)
    ok('8.1',a==-cmpE(v,u))
    if a<=0 and b<=0: ok('8.5',c<=0 and (c<0 or a==b==0),u,v,w)
def two(u,v):
    if u!=S:
        r=s1(u,v); ok('8.3',(r<=0 or cmpE(u,v)>0) and (r!=0 or cmpE(u,v)>=0),u,v)
        ok('8.2',(s1(u,v)>0 or s2(u,v)==s1(u,v)) and (s2(u,v)>0 or s3(u,v)<=0) and (s2(u,v)>=0 or s3(u,v)<0) and s3(u,v)==cS(u[3],((v,O),)))
        ok('8.4',cmpE(u[1],u)<0 and (cmpE(u[2],u)<0 or u[3]==()) and cS(u[3],((u,O),))<=0)
    if cmpE(u,v)==0: ok('12.3',tid(u)==tid(v),u,v)
for u in L2[:260]:
    for v in L2: two(u,v)
for _ in range(400000):
    u,v,w=(rnd.choice(Es) for _ in '123'); tri(u,v,w); two(u,v)
order=sorted(rnd.sample(Es,300),key=__import__('functools').cmp_to_key(cmpE))
for u,v,w in itertools.combinations(order,3): tri(u,v,w)
for u in Es: ok('12.1, 12.2',cmpE(tid(u),u)==0 and reduced(tid(u)) and (not reduced(u) or tid(u)==u))
Q=[rs(2) for _ in range(500)]; Qs=[x for x in Q if srt(x)]+[sm([rx(1) for _ in '12'],read(2,[rnd.randint(0,1+k) for k in range(rnd.randint(0,5))])) for _ in range(300)]
for _ in range(60000):
    n,m=sorted((rnd.randint(0,2),rnd.randint(0,2))); p,p1=sorted((rnd.choice(Es),rnd.choice(Es)),key=__import__('functools').cmp_to_key(cmpE)); q,q1=sorted((rnd.choice(Es),rnd.choice(Es)),key=__import__('functools').cmp_to_key(cmpE)); c,c1=sorted((rnd.choice(Q),rnd.choice(Q)),key=__import__('functools').cmp_to_key(cS))
    if rnd.random()<.4: p1=p
    if rnd.random()<.4: q1=q
    ok('8.6',cmpE((n,p,q,c),(m,p1,q1,c1))<=0)
    x,x1=rnd.choice(Q),rnd.choice(Q); y,y1=rnd.choice(Qs),rnd.choice(Q); z=rnd.choice(Q); f,g=rnd.choice(sN),rnd.choice(sN)
    ok('9.6',sad(sad(x,y1),z)==sad(x,sad(y1,z)) and smu(smu(x,f),g)==smu(x,add(f,g)))
    ok('9.3, 9.4',cS(x,sad(x,y1))<=0 and cS(y,sad(x,y))<=0)
    if cS(x,x1)<=0 and cS(y,y1)<=0: ok('9.5',cS(sad(x,y),sad(x1,y1))<=0)
    if cS(x,x1)<=0 and nc(f,g)<=0: ok('9.7',cS(smu(x,f),smu(x1,g))<=0 and cS(x,smu(x,f))<=0)
    z=rnd.choice(Qs); ok('9.2',srt(sad(y,z)) and srt(smu(y,f)))
    if y: ok('9.1',cS(y[1:],y)<0)
# scripts and words
def rw(d,n): return tuple(rnd.randint(0,d+k-1) if d+k else 0 for k in range(n))
for _ in range(20000):
    d=rnd.randint(1,3); w=rw(d,rnd.randint(0,6)); z=rw(d,rnd.randint(0,5)); E=[rx(1) for _ in range(d)]
    a,b,c=read(d,w),read(d,z),read(d,join(d,w,z))
    ok('12.5',base(a)<=set(w) and all(q<d for q in base(a)))
    ok('12.9',sm(E,c)==sad(sm(E,a),sm(E,b)) and cnf(c)==add(cnf(a),cnf(b)) and scoped(join(d,w,z),d))
    n=rnd.randint(0,3); f=lambda p:p if p<d else p+n
    ok('12.6',fsk(f,sk(a))==sk(read(d+n,tuple(map(f,w)))))
    t=read(rnd.randint(1,3),rw(2,rnd.randint(0,5))); x=read(2,rw(2,3))
    ok('12.8',sm(E,app(x,t))==sad(sm(E,x),sm(E,t)) and cnf(app(x,t))==add(cnf(x),cnf(t)))
    i=rnd.randint(0,2); t1=sel(lambda p:p==i,t); ok('12.7',sm(E,process(i,x,t1))==smu(sm(E,x),cnf(t1)) and cnf(process(i,x,t1))==mul(cnf(x),cnf(t1)))
for f in Ns:
    w=pw(f)
    if len(w)<200: ok('12.10',all(w[k]==0 or 3<=w[k]<3+k for k in range(len(w))) and cnf(read(3,w))==f)
# sources, legal or not
def rp(d,leg=True):
    r=rnd.random()
    if d==0 or r<.2: return S
    if r<.4: return R(rp(d-1,leg))
    K=[rp(d-1,leg) for _ in range(rnd.choice([0,1,1,2]))]; n=rnd.randint(0,3)
    w=rw(len(K),n) if K else ()
    if not leg: w=tuple(rnd.randint(0,4) for _ in range(n))
    return M(rp(d-1,leg),rp(d-1,leg),K,w)
Ps=list(dict.fromkeys([rp(3) for _ in range(1500)])); Ls=list(dict.fromkeys(Ps+[rp(2,False) for _ in range(500)]))
hit=0
for p in Ls:
    for n in(0,1,2): ok('10.4',Src(sh(p)) and val(n,sh(p))==((ev(p,n),O),))
for _ in range(150000):
    p,q=rnd.choice(Ls),rnd.choice(Ls)
    if emb(sh(p),sh(q)): hit+=1; ok('10.8',all(cmpE(ev(p,n),ev(q,n))<=0 for n in(0,1,3)))
def subs(x):
    yield x
    if x[0]=='b':
        for y in x[2:]: yield from subs(y)
Tr=list(dict.fromkeys(y for p in Ls[:400] for y in subs(sh(p)) if Am(y)))
for x in Tr: ok('10.5',all(cS(val(n,x),val(n+1,x))<=0 for n in(0,1,2)))
for _ in range(200000):
    x,y=rnd.choice(Tr),rnd.choice(Tr)
    if emb(x,y): ok('10.7',all(cS(val(n,x),val(n,y))<=0 for n in(0,1))); 
    if Ex(x) and Ex(y) and emb(x,y): ok('10.6',nc(ord_(x),ord_(y))<=0)
for p in Ps:
    for n in(0,1): ok('13.2',printable(n,ev(p,n)))
    t=tid(ev(p,0)); ok('12.4',printable(0,t)); ok('12.12, 13.3',ev(canon(p),0)==t and legal(canon(p)))
t0=time.time(); codes={}
for p in sorted(set(map(canon,Ps)),key=lambda p:len(RR(0,p))):
    U=prt(p)
    if len(U)>260 or time.time()-t0>1500: break
    q=parse(U); ok('13.1 and round trip',q is not None and legal(q) and prt(q)==U,p); codes[U]=ev(canon(q),0)
    V=list(U); k=rnd.randrange(len(V)); xs,m=V[k]; h=rnd.randrange(len(xs)); V[k]=(xs[:h]+(xs[h]+1,)+xs[h+1:],m)
    for W in(tuple(V),U[:k],U[:k]+U[k+1:]):
        q=parse(W); ok('changed tapes: undefined or legal',q is None or legal(q)); 
        if q is not None: C['changed tapes parsed']=C.get('changed tapes parsed',0)+1
l=list(codes.items())
for (U,a),(V,b) in itertools.combinations(l,2): ok('13.4',cmpE(a,b)!=0)
for n,c in C.items(): print(n,c)
print('embeddings met',hit,'; codes',len(l),'; longest',max(len(U) for U in codes))
