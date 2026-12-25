"""Program check for finite-codes-exact: heights and sizes of the names, for exactly the Lean clauses of
RoadWeakBaseCovUpQuo (pW pL sb pC pM pT) and RoadWeakBaseCovUpBoxDef (ht nx pN nN qC qN).
Label tree: None = 0, (P,b) = Kp P b. Word: tuple of letters (0,b) [Kp(rest,b)] / (1,Q) [Kp(Q,rest)].
Set of trees: 'E', ('S',m,M), ('D',X). Part: ('C',X,Y) ('N',) ('L',T) ('B',T,n) ('W',X). Lists: tuples.
Term: 'c','n',('g',x),('h',x,y),('f',x,y,z),('k',b,x). Name: tuple of boxes ('c',) ('n',) ('g',p) ('h',p,q) ('f',p,q,r) ('k',p,L,d); a place is '*' or a name."""
import random, sys
from functools import lru_cache
sys.setrecursionlimit(100000)
M=lru_cache(None)
@M
def rd(t): return 0 if t is None else rd(t[1])+1
@M
def hb(t): return 0 if t is None else 1+max(hb(t[0]),hb(t[1]))
@M
def nb(t): return 1 if t is None else 1+nb(t[0])+nb(t[1])
@M
def Lt(x,y):
    if x is None: return True
    if y is None: return False
    return Lt(x,y[0]) or Lt(x,y[1]) or Lt(x[1],y[1]) and (rd(x[1])<=rd(y[1]) and Lt(x[0],y[0]) or In(x,y[0]))
@M
def In(x,y): return y is not None and (rd(x[1])<=rd(y[1]) and Lt(x[0],y[0]) or In(x,y[0]) or In(x,y[1]))
Bl=lambda d,n: n==0 or d+1<n
def words(t):                                       # all readings of t
    if t is None: yield (); return
    for w in words(t[0]): yield ((0,t[1]),)+w
    for w in words(t[1]): yield ((1,t[0]),)+w
def pick(l): return RNG.choice(l) if l else None
RNG=random.Random(0)
@M
def nq(B,C):
    l=('W',(('L',C),)); return ('D',(('C',(('W',(('C',(l,),(('B',B,0),)),)),),(l,)),))
@M
def T(t,X):                                         # None = not a member
    if X=='E':
        if t is None: return ('D',())
        a,b=T(t[1],'E'),T(t[0],'E')
        return nq(a,('S',rd(t[1]),(('B',b,0),)))
    if X[0]=='D':
        c=[q for w in words(t) for q in [W(w,X[1])] if q is not None]
        return ('D',pick(c)) if c else None
    if t is None: return ('D',())
    a,b=T(t[1],X),T(t[0],X); r=rd(t[1])
    if a is None or b is None: return None
    if r<X[1]: return nq(a,('S',r,MM(t,X[2])+(('B',b,X[1]+1),)))
    c=CC(t,X[2])
    return None if c is None else nq(a,('S',X[1],c))
def part(w,b,r,X):
    y=b[0]
    if y=='C':
        c=[]
        for i in range(len(w)+1):
            u,v=W(w[:i],b[1]),W(w[i:],b[2])
            if u is not None and v is not None: c.append((('C',u,b[2]),('C',b[1],v))+r)
        return pick(c)
    if y=='N': return r if not w else None
    if y=='L':
        if len(w)==1 and w[0][0]==1:
            q=T(w[0][1],b[1]); return None if q is None else (('L',q),)+r
        return None
    if y=='B':
        if len(w)==1 and w[0][0]==0 and Bl(rd(w[0][1]),b[2]):
            q=T(w[0][1],b[1]); return None if q is None else (('B',q,b[2]),('B',b[1],rd(w[0][1])+1))+r
        return None
    if not w: return r
    c=[]
    for i in range(1,len(w)+1):
        u,v=W(w[:i],b[1]),W(w[i:],(b,))
        if u is not None and v is not None: c.append((('W',u),('C',(('W',u),),(('C',b[1],v),)))+r)
    return pick(c)
@M
def W(w,X):
    if not X: return None
    q=part(w,X[0],X[1:],X)
    if q is not None: return q
    q=W(w,X[1:]); return None if q is None else (X[0],)+q
def sb(P,F):
    q=T(P,F); return F if q is None else q
def CC(t,X):
    if not X: return None
    r=rd(t[1]); F,n=X[0][1],X[0][2]
    if len(X)>1 and r+1<X[1][2]:
        c=CC(t,X[1:]); return None if c is None else (('B',sb(t[0],F),n),)+c
    q=T(t[0],F)
    return (('B',q,n),('B',F,r+1))+X[1:] if Bl(r,n) and q is not None else None
def MM(t,X): return tuple(('B',sb(t[0],b[1]),b[2]) for b in X)
# ---- measures: ha of a set / part (numbers count as they are), hl of a list
@M
def ha(X):
    if X=='E': return 0
    y=X[0]
    if y=='S': return 1+max(X[1],hl(X[2]))
    if y=='D' or y=='W': return 1+hl(X[1])
    if y=='C': return 1+max(hl(X[1]),hl(X[2]))
    if y=='N': return 1
    if y=='L': return 1+ha(X[1])
    return 1+max(ha(X[1]),X[2])
@M
def hl(X): return 0 if not X else 1+max(ha(X[0]),hl(X[1:]))
Fq=lambda q,s:3+q+s
Hq=lambda q,s:Fq(q,s+4)
Nj=lambda j:Fq(2,1+4*j)
nu=lambda n:Hq(2,1+2+Fq(2,1)) if n==0 else Nj(n-1)
@M
def sv(X):                                          # symbols of v X, nothing dropped
    if X=='E': return 10
    y=X[0]
    if y=='C': return Hq(2,1+4+Hq(2,sl(X[1]))+Hq(2,sl(X[2])))
    if y=='N': return 2
    if y=='L': return Hq(2,3+sv(X[1]))
    if y=='B': return Hq(2,5+sv(X[1])+nu(X[2]))
    if y=='W': return Hq(Nj(0),sl(X[1]))
    if y=='D': return Hq(2,sl(X[1]))
    return Hq(Nj(X[1]+1),sl(X[2]))
@M
def sl(X): return 1 if not X else 2+sv(X[0])+sl(X[1:])
# ---- names with boxes
subs=lambda t:() if t in('c','n') else t[2:] if t[0]=='k' else t[1:]
@M
def wt(t): return 1 if isinstance(t,str) else 1+sum(map(wt,subs(t)))+(nb(t[1]) if t[0]=='k' else 2 if t[0]=='g' else 1 if t[0]=='h' else 0)
EN=(('n',),)
TOP=(('c',),('n',),('g','*'),('h','*','*'),('f','*','*','*'),('k','*','E',0))
pl=lambda W,p:W if p=='*' else p
tail=lambda b:'n' if b[1] is None else ('h','n',tail(b[1]))   # Bl tail: tb b, for b not 0
def K2(W): return ('f','*','*','*') in W and ('h','*','*') in W and ('n',) in W
def nN(c,W):
    o=()
    for b in W:
        if b==('h','*','*'): o+=(('h',c[0],'*'),('h','*',c[1]))
        elif b[0]=='k' and b[1]=='*': o+=(('k','*',b[2],c[2]),('k',c[0],'E',0))
        else: o+=(b,)
    return o
@M
def Q(t,W):                                         # None = not a member
    if t=='c': return ((('n',),) if ('n',) in W else ()) if ('c',) in W else None
    if t=='n': return tuple(b for b in W if b[0] in 'cf') if ('n',) in W else None
    for i,b in enumerate(W):
        if b[0]!=t[0]: continue
        if t[0]=='k':
            x=Q(t[2],pl(W,b[1])); L=T(t[1],b[2]); d=rd(t[1])
            if x is None or L is None or not Bl(d,b[3]): continue
            if K2(W) and b[1]=='*':
                q=Q(t[2],W)
                p=q if t[1] is None else nN((q,Q(tail(t[1]),W) or (),d+1),W)
                new=(('k','*',L,b[3]),('k',p,'E',0))
            else: new=(('k',b[1],L,b[3]),('k',b[1],b[2],d+1),('k',x,b[2],b[3]))
        else:
            q=[Q(x,pl(W,p)) for x,p in zip(t[1:],b[1:])]
            if None in q: continue
            new=tuple(b[:j+1]+(q[j],)+b[j+2:] for j in range(len(q)))
        return W[:i]+new+W[i+1:]
    return None
@M
def hw(W):
    if W=='*' or not W: return 0
    b=W[0]
    if b[0]=='k': s=max(hw(b[1]),ha(b[2]),b[3])
    else: s=max([1 if b[0] in'gh' else 0]+[hw(p) for p in b[1:]])
    return 1+max(hw(W[1:]),s)
@M
def sW(W):                                          # upper bound for the symbols of V W: sums, and the number q
    if W=='*': return 0
    s=8; q=2
    for b in W:
        if b[0] in 'cn': m=5+(sW(()) + 2)*3
        elif b[0]=='k': m=5+1+sW(b[1])+2+sv(b[2])+2+nu(b[3])+2; q=max(q,sv(b[2])+20)
        else: m=5+1+sum(sW(p)+2 for p in b[1:])+(2-len(b[2:]))*22
        s+=m+2
    return s+q+11
# ---- tests
def rl(rng,n):
    if n<=0: return None
    k=rng.randint(0,n-1); return (rl(rng,k),rl(rng,n-1-k))
def rt(rng,n,lab):
    if n<=1: return 'c'
    y=rng.choice('ghfkkk')
    if y=='k': return ('k',rl(rng,rng.randint(0,lab)),rt(rng,n-1,lab))
    if y=='g': return ('g',rt(rng,n-1,lab))
    if y=='h': k=rng.randint(1,max(1,n-2)); return ('h',rt(rng,k,lab),rt(rng,n-1-k,lab))
    a=rng.randint(1,max(1,n-3)); b=rng.randint(1,max(1,n-2-a)); z=n-1-a-b
    return ('f',rt(rng,a,lab),rt(rng,b,lab),'n' if z<1 or rng.random()<.3 else rt(rng,z,lab))
def cells(X): return 1+sum(cells(x) for x in X) if isinstance(X,tuple) else 1
def testL(runs,seed,K):
    global RNG
    st=bad=ctl=val=lost=al=vc=0; add=mul=0; deep=0; vr=0
    for r in range(runs):
        rng=random.Random(seed+r); RNG=random.Random(r)
        for f in (T,W): f.cache_clear()
        X='E'; pool=[rl(rng,rng.randint(0,9)) for _ in range(40)]; seq=[]
        for d in range(7):
            c=[x for x in pool if not any(Lt(s,x) for s in seq)]
            if not c: break
            t=rng.choice(c); Y=T(t,X)
            if Y is None: lost+=1; break
            st+=1; deep=max(deep,d+1); a,b,h=ha(X),ha(Y),hb(t)
            add=max(add,(b-a)/(h+1)); mul=max(mul,b/((a+1)*(h+1)))
            bad+= b>K*(a+1)*(h+1); ctl+= b>a+h+1; val+= sv(Y)>2**(4*b+7); vc+= sv(Y)>40*b; vr=max(vr,(sv(Y).bit_length()-7)/max(1,b))
            seq.append(t); X=Y
            for x in pool:
                if not any(Lt(s,x) for s in seq): al+=1; lost+= T(x,X) is None
            if ha(X)>60 or cells(X)>30000: break
    print('LABEL SETS steps',st,'deepest',deep,'| bound wrong',bad,'values wrong',val,'| lost',lost,'of',al,'| (new-old)/(h+1) up to %.2f, new/((old+1)(h+1)) up to %.2f, log2 value/height %.2f'%(add,mul,vr),'| control "h grows by at most hb t + 1": wrong',ctl,'| control "value at most 40 h symbols": wrong',vc,flush=True)
def testW(runs,seed,K,n,lab):
    global RNG
    st=bad=ctl=val=vc=0; mul=0; add=0; deep=0
    for r in range(runs):
        rng=random.Random(seed+r); RNG=random.Random(r)
        for f in (T,W,Q): f.cache_clear()
        X=TOP
        for d in range(6):
            for _ in range(30):
                t=rt(rng,rng.randint(1,n),lab)
                if t!='c' and Q(t,X) is not None: break
            else: break
            Y=Q(t,X); st+=1; deep=max(deep,d+1); a,b,h=hw(X),hw(Y),wt(t)
            mul=max(mul,b/((a+1)*h*h)); add=max(add,(b-a)/h)
            bad+= b>K*(a+1)*h*h; ctl+= b>a+h; vc+= sW(Y)>200*b; val+= sW(Y)>2**(4*b+7)
            X=Y
            if cells(X)>20000: break
    print('NAMES steps',st,'deepest',deep,'| bound wrong',bad,'values wrong',val,'| (new-old)/|t| up to %.2f, new/((old+1)|t|^2) up to %.2f'%(add,mul),'| control "grows by at most |t|": wrong',ctl,'| control "value at most 200 h symbols": wrong',vc,flush=True)
if __name__=='__main__':
    s=int(sys.argv[1]); 
    testL(400,s,16); testW(1500,s,40,8,4); testW(1500,s,40,14,2)
