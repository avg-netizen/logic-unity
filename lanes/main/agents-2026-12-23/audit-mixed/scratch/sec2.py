#!/usr/bin/env python3
"""sec2.py: section 2 of finite-proof-second/PROOF.md, programmed from the TEXT alone (no look at the library's code while writing), and compared with the library's functions on random legal sources.
python3 sec2.py gen  -> Sec2.lean (the same sources, and the library's answers by #eval);  ./chk.sh Sec2;  python3 sec2.py cmp -> compares."""
import random,sys,re,os,functools
sys.setrecursionlimit(100000)
S=os.path.dirname(os.path.abspath(__file__))+'/'
# notations: tuple of (e,n), leading first; () is 0
def ncmp(a,b):
    for (e,n),(f,m) in zip(a,b):
        c=ncmp(e,f)
        if c: return c
        if n!=m: return -1 if n<m else 1
    return (len(a)>len(b))-(len(a)<len(b))
def ins(e,n,x):
    if not x: return ((e,n),)
    (g,m),r=x[0],x[1:]
    c=ncmp(e,g)
    return x if c<0 else ((e,n+m),)+r if c==0 else ((e,n),)+x
def nadd(a,b): return b if not a else ins(a[0][0],a[0][1],nadd(a[1:],b))
def nmul(a,f): return () if not a else a if not f else ((nadd(a[0][0],f),1),)
ONE=(((),1),)
# scripts: None | ('say',p) | ('seq',s,t) | ('loop',s,a)
def live(s): return False if s is None else True if s[0]=='say' else live(s[1]) or live(s[2]) if s[0]=='seq' else live(s[1])
def cnf(s): return () if s is None else ONE if s[0]=='say' else nadd(cnf(s[1]),cnf(s[2])) if s[0]=='seq' else nmul(cnf(s[1]),cnf(s[2]))
def sel(i,s,eq):
    if s is None: return None
    if s[0]=='say': return s if (s[1]==i)==eq else None
    return ('seq',sel(i,s[1],eq),sel(i,s[2],eq)) if s[0]=='seq' else ('loop',sel(i,s[1],eq),s[2])
def process(i,x,t):
    if t is None: return x
    if t[0]=='say': return ('loop',x,('say',0)) if t[1]==i else ('seq',x,t)
    if t[0]=='seq': return process(i,process(i,x,t[1]),t[2])
    s,a=t[1],t[2]
    if not live(a): return process(i,x,s)
    b,c=sel(i,s,True),sel(i,s,False)
    return ('loop',('seq',x,c),('loop',b,a)) if live(b) else ('seq',x,('loop',c,a))
def read(d,w): return None if not w else process(d,('say',w[0]),read(d+1,w[1:]))
# sources: 's' | ('r',t) | ('m',p,q,(K..),(w..));  expressions: 0 | (n,p,q,c), c tuple of (o,e), o None or expression
def flip(r): return -r
@functools.lru_cache(None)
def ecmp(u,v):
    if u==0 or v==0: return (u!=0)-(v!=0)
    n,p,q,c=u; m,p1,q1,c1=v
    if n<m: return s1(u,v)
    if n>m: return -s1(v,u)
    a=ecmp(p,p1)
    if a<0: return s2(u,v)
    if a>0: return -s2(v,u)
    b=ecmp(q,q1)
    return s3(u,v) if b<0 else -s3(v,u) if b>0 else scmp(c,c1)
def s3(u,x): return scmp(u[3],((x,()),))
def s2(u,x):
    a=ecmp(u[2],x)
    return 1 if a>0 else s3(u,x) if a<0 else (0 if not u[3] else 1)
def s1(u,x): return s2(u,x) if ecmp(u[1],x)<0 else 1
def tcmp(s,t):
    (o,e),(o1,f)=s,t
    if o is None or o1 is None:
        if o is None and o1 is None: return ncmp(e,f)
        return -1 if o is None else 1
    return ecmp(o,o1) or ncmp(e,f)
def scmp(c,d):
    for s,t in zip(c,d):
        r=tcmp(s,t)
        if r: return r
    return (len(c)>len(d))-(len(c)<len(d))
def oplus(x,y):
    if not y: return x
    k=[]
    for h in x:
        if tcmp(h,y[0])<0: break
        k.append(h)
    return tuple(k)+y
def odot(x,f): return () if not x else x if not f else ((x[0][0],nadd(x[0][1],f)),)
def ssum(K,s):
    d=len(K)
    if s is None: return ()
    if s[0]=='say': return ((K[s[1]] if s[1]<d else None,()),)
    return oplus(ssum(K,s[1]),ssum(K,s[2])) if s[0]=='seq' else odot(ssum(K,s[1]),cnf(s[2]))
@functools.lru_cache(None)
def comp(p,n):
    if p=='s': return 0
    if p[0]=='r': return comp(p[1],n+1)
    _,a,b,K,w=p
    return (n,comp(a,n),comp(b,n),ssum([comp(k,n) for k in K],read(len(K),w)))
# trees: ('a',i) | ('b',i,x,y,z)
def E(s):
    if s is None: return ('a',0)
    if s[0]=='say': return ('a',1)
    if s[0]=='seq': return ('b',0,E(s[1]),E(s[2]),('a',0))
    return ('b',1,E(s[1]),E(s[2]),('a',0)) if live(s[1]) else ('a',0)
def A(K,s):
    if s is None: return ('a',0)
    if s[0]=='say': return K[s[1]] if s[1]<len(K) else ('a',1)
    if s[0]=='seq': return ('b',0,A(K,s[1]),A(K,s[2]),('a',0))
    return ('b',1,A(K,s[1]),E(s[2]),('a',0)) if live(s[1]) else ('a',0)
@functools.lru_cache(None)
def shp(p):
    if p=='s': return ('a',2)
    if p[0]=='r': return ('b',3,('a',0),('a',0),shp(p[1]))
    return ('b',2,shp(p[1]),shp(p[2]),A([shp(k) for k in p[3]],read(len(p[3]),p[4])))
@functools.lru_cache(None)
def emb(s,t):
    if t[0]=='a': return s==t
    return any(emb(s,x) for x in t[2:]) or (s[0]=='b' and s[1]==t[1] and all(emb(x,y) for x,y in zip(s[2:],t[2:])))
def hd(c):
    for o,_ in c:
        if o is not None: return o
    return 0
@functools.lru_cache(None)
def tidy(u):
    if u==0: return 0
    i,a,b,c=u
    w=(i,tidy(a),tidy(b),tuple((None if o is None else tidy(o),e) for o,e in c))
    return w[2] if ecmp(w,w[2])==0 else hd(w[3]) if ecmp(w,hd(w[3]))==0 else w
def sh(a,n,w): return [p+n if p>=a else p for p in w]
def join(w,z): return w+sh(3,len(w),z)
def pw(f):
    if not f: return []
    (a,k),b=f[0],f[1:]
    u=[0]+[3 if p==0 else p+1 for p in pw(a)]
    r=[]
    for _ in range(k): r=join(r,u)
    return join(r,pw(b))
def dig(d,k,f): return [k]+[d if p<3 else d+1+p-3 for p in pw(f)]
def digits(d,i,s):
    if not s: return []
    g=dig(d,i,s[0][1])
    return g+sh(d,len(g),digits(d,i+1,s[1:]))
def real(i,u):
    if u==0: return 's'
    j,a,b,s=u
    r=('m',real(j,a),real(j,b),tuple('s' if o is None else real(j,o) for o,_ in s),tuple(digits(len(s),0,s)))
    for _ in range(j-i): r=('r',r)
    return r
def canon(p): return real(0,tidy(comp(p,0)))
# tapes: list of (row, step)
STEM=[((0,1,2),1),((0,1,2,3),1),((0,1,2,3,4),2)]
F=[((0,1,2,3,4,5),3),((3,4,5,6),1),((3,4,5,6,7),2),((5,6,7,8),1),((0,1,2,6,8,9),3)]
def mp(f,V): return [(tuple(f(x) for x in r),m) for r,m in V]
def node(j,k): return ((0,1,2,j,k,k+1),3)
def rel(c,d,V): return mp(lambda x: x if x<3 else 3+min(c,d) if x==3 else x+d,V)
def dbl(V,A,j): return A+rel(j-3,j-4+len(A),V)
def Bl(P,j,k): return [((3,4,j,k,k+1),2),node(j,k+1),((3,4,j,k,k+2,k+3),3),node(j,k+3)]+rel(k-1,k,P)
def up(o,W,V): return mp(lambda x: x+W if x>=o else x,V)
def T(k,j):
    if k==0: return up(5,j-5,[((3,4,5,6),1),node(5,6)])
    A=T(k-1,j);n=len(A)
    return A+Bl([],j,j+n)+[((3,4,j,j+n+2,j+n+4,j+n+5),3),node(j,j+n+5)]
def slot(U): return len(U)+4
def rows(k,p):
    if p=='s': return F
    if p[0]=='r': return rows(k+1,p[1])
    P,Q=rows(k,p[1]),rows(k,p[2]);K,w=p[3],p[4];d=len(K)
    def L(j):
        t=T(k,j); return t+dbl(Q,Bl(P,j,j+len(t)),j+len(t))
    U=P+L(slot(P));o=slot(U);out=[];Ws=[]
    for i in w:
        W=len(out);Ws.append(W)
        out+= up(o,W,dbl(rows(k,K[i]),L(o),o)) if i<d else [node(o+Ws[i-d],o+W)]
    return U+out
def prt(p): return STEM+rows(0,canon(p))
# random legal sources
def rnd(r,n):
    if n<=0 or r.random()<.15: return 's'
    if r.random()<.25: return ('r',rnd(r,n-1))
    d=r.randint(0,2)
    w=tuple(r.randrange(d+k) if d+k else 0 for k in range(r.randint(0,4))) if d else tuple()
    return ('m',rnd(r,n-1),rnd(r,n-2),tuple(rnd(r,n-2) for _ in range(d)),w)
def srcs():
    r=random.Random(7);out=[]
    while len(out)<90:
        p=rnd(r,3)
        if p not in out: out.append(p)
    return out
def big():  # longer words, for notations with nested exponents
    r=random.Random(11);out=[]
    while len(out)<40:
        d=r.randint(1,2);w=tuple(r.randrange(d+k) for k in range(r.randint(3,6)))
        p=('m','s','s',tuple(r.choice(['s',('r','s'),('r',('m','s','s',(),())),('m','s','s',(),())]) for _ in range(d)),w)
        if p not in out: out.append(p)
    return out
def lean(p):
    if p=='s': return '.seed'
    if p[0]=='r': return f'(.raise {lean(p[1])})'
    return f'(mv {lean(p[1])} {lean(p[2])} [{", ".join(map(lean,p[3]))}] [{", ".join(map(str,p[4]))}])'
ALL=srcs()+big()
H=lambda s:sum((i+1)*(ord(c)) for i,c in enumerate(s))%1000003
def tp(V): return ' '.join('.'.join(map(str,r))+'/'+str(m) for r,m in V)
def answers():
    n=len(ALL);e=[comp(p,0) for p in ALL];c=[canon(p) for p in ALL]
    o='<=>'
    yield 'cmp '+''.join(o[ecmp(a,b)+1] for a in e for b in e)
    yield 'emb '+''.join('1' if emb(shp(a),shp(b)) else '0' for a in ALL for b in ALL)
    for i,p in enumerate(ALL):
        U=STEM+rows(0,p)
        yield f'tape {i} {len(U)} {H(tp(U))} {len(prt(p))} {H(tp(prt(p)))}'
if sys.argv[1]=='gen':
    t='''import LogicUnity.CrossRepo.RoadFiniteProofAudOrder
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Product
/-! Written by `sec2.py`: the library's comparator, tree embedding, tapes and canonical tapes on the sources of `sec2.py`. -/
def mv (p q : Mixed) (ks : List Mixed) (w : List ℕ) : Mixed := .move p q ks.length (fun i => ks[i]) w
'''
    for i in range(0,len(ALL),10): t+=f'def l{i} : List Mixed := [{", ".join(map(lean,ALL[i:i+10]))}]\n'
    t+='def all : Array Mixed := ('+' ++ '.join(f'l{i}' for i in range(0,len(ALL),10))+''').toArray
def tp (V : Pat) : String := " ".intercalate (V.map fun r => ".".intercalate (r.1.map toString) ++ "/" ++ toString r.2)
def H (s : String) : ℕ := (s.toList.foldl (fun (x : ℕ × ℕ) c => (x.1 + x.2 * c.toNat, x.2 + 1)) (0, 1)).1 % 1000003
#eval show IO Unit from do
  let e := all.map (Mixed.toExpr 0)
  let mut s := ""
  for a in e do for b in e do s := s ++ (match cmpExpr a b with | .lt => "<" | .eq => "=" | .gt => ">")
  IO.println ("cmp " ++ s)
  s := ""
  for a in all do for b in all do s := s ++ (if Mixed.test a b then "1" else "0")
  IO.println ("emb " ++ s)
  for h : i in [0:all.size] do
    let p := all[i]
    let U := p.tape epsStep
    let V := Mixed.Normal.emitTape (epsStep 5) p
    IO.println s!"tape {i} {U.length} {H (tp U)} {V.length} {H (tp V)}"
#eval (all.all Mixed.ok, all.size)
-- the parser on the printed tapes: recognized, and a canonical tape is a canonical code
#eval show IO Unit from do
  let mut bad := 0; let mut code := 0
  for p in all[0:40] do
    let V := Mixed.Normal.emitTape (epsStep 5) p
    if (Mixed.Parse.decode (epsStep 5) V).isNone then bad := bad + 1
    if decide (Mixed.Normal.standard (epsStep 5) V) then code := code + 1
  IO.println s!"parser: {bad} not recognized, {code} of 40 canonical"
'''
    open(S+'Sec2.lean','w').write(t)
else:
    L=[l for l in open(S+'Sec2.log').read().split('\n') if re.match('cmp |emb |tape ',l)]
    P=list(answers());bad=[(a[:80],b[:80]) for a,b in zip(L,P) if a!=b]
    print(len(L),len(P),'lines; differences:',len(bad),bad[:3]);s=P[0][4:]
    print('sources',len(ALL),'cmp',{k:s.count(k) for k in '<=>'},'emb true',P[1].count('1'),'longest tape',max(int(l.split()[2]) for l in P[2:]))
    n=len(ALL);e=P[1][4:];print('L2 test: covered but larger:',sum(e[i*n+j]=='1' and s[i*n+j]=='>' for i in range(n) for j in range(n)))
