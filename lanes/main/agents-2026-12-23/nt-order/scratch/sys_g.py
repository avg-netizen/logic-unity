"""The system M_G: expressions from the seed by <0;p,q;s>, <1;0,q;s>, <2;0,q;s> with q <= Gam = <0;one,0;[]>, exponents 0. Ranked sets for the terms over c, h, k."""
import sys, os, random
from functools import cmp_to_key
here=os.path.dirname(os.path.abspath(__file__)); sys.dont_write_bytecode=True
sys.path[:0]=[here+'/../../paper-read/scratch']
import defs as D
from defs import S,O,cmpE,cS
def srt(xs): return tuple(sorted(((x,O) for x in xs), key=cmp_to_key(D.cT), reverse=True))
at=lambda s:[x[0] for x in s]
G=lambda xs:(0,S,S,srt(xs))
one=G([]); Gam=(0,one,S,()); Om=G([one]); ell=(0,S,Om,())
def phi(q,xs): return (0,S,q,srt(xs))
def inMG(u):
    if u==S: return True
    n,p,q,s=u
    if not(n==0 or n==1 and p==S or n==2 and p==S and cmpE(q,Gam)<=0): return False
    return inMG(p) and inMG(q) and all(e==O and inMG(a) for a,e in s) and s==srt(at(s))
# --- ranked sets: value (list of atoms below Gam), leq, quot(t) -> (set, map)
class Empty:
    def val(s): return []
    def leq(s,x,y): raise AssertionError
    def quot(s,t): raise AssertionError
class Unit(Empty):
    def val(s): return [S]
    def leq(s,x,y): return True
    def quot(s,t): return Empty(), None
class Sum:
    def __init__(s,*X): s.X=X
    def val(s): return [a for X in s.X for a in X.val()]
    def leq(s,x,y): return x[0]==y[0] and s.X[x[0]].leq(x[1],y[1])
    def quot(s,t):
        i,u=t; Y,f=s.X[i].quot(u)
        return Sum(*[Y if j==i else X for j,X in enumerate(s.X)]), lambda x:(i,f(x[1])) if x[0]==i else x
class Prod:
    def __init__(s,*X): s.X=X
    def val(s): return [G([a for X in s.X for a in X.val()])] if all(X.val() for X in s.X) else []
    def leq(s,x,y): return all(X.leq(a,b) for X,a,b in zip(s.X,x,y))
    def quot(s,t):
        Q=[X.quot(u) for X,u in zip(s.X,t)]
        def f(x):
            for i,X in enumerate(s.X):
                if not X.leq(t[i],x[i]): return i, x[:i]+(Q[i][1](x[i]),)+x[i+1:]
            raise AssertionError
        return Sum(*[Prod(*[Q[i][0] if j==i else X for j,X in enumerate(s.X)]) for i in range(len(t))]), f
class Words:
    def __init__(s,X): s.X=X
    def val(s): return [phi(one,s.X.val()+[S])]
    def leq(s,v,w):
        i=0
        for b in w:
            if i<len(v) and s.X.leq(v[i],b): i+=1
        return i==len(v)
    def quot(s,t):
        if not t: return Empty(), None
        Q=[s.X.quot(u) for u in t]
        def f(w):
            out=[]; cur=[]; i=0
            for b in w:
                if s.X.leq(t[i],b): out+=[tuple(cur),b]; cur=[]; i+=1; assert i<len(t)
                else: cur.append(Q[i][1](b))
            return i, tuple(out+[tuple(cur)])
        return Sum(*[Prod(*[Y for i in range(j+1) for Y in ([Words(Q[i][0])]+([s.X] if i<j else []))]) for j in range(len(t))]), f
class T:
    """trees over a binary symbol, unary symbols with labels in A, constants in C"""
    def __init__(s,A,C): s.A,s.C=A,C
    def val(s): return [phi(G(s.A.val()+[S]), s.C.val()+[S])] if s.C.val() else []
    def leq(s,x,y):
        if y[0]=='c': return x[0]=='c' and s.C.leq(x[1],y[1])
        if y[0]=='a': return s.leq(x,y[2]) or x[0]=='a' and s.A.leq(x[1],y[1]) and s.leq(x[2],y[2])
        return s.leq(x,y[1]) or s.leq(x,y[2]) or x[0]=='b' and s.leq(x[1],y[1]) and s.leq(x[2],y[2])
    def quot(s,t):
        if t[0]=='c':
            C,g=s.C.quot(t[1])
            def f(x): return ('c',g(x[1])) if x[0]=='c' else ('a',x[1],f(x[2])) if x[0]=='a' else ('b',f(x[1]),f(x[2]))
            return T(s.A,C), f
        if t[0]=='a':
            A,g=s.A.quot(t[1]); Y,k=s.quot(t[2])
            def f(x):
                if x[0]=='c': return ('c',(0,x[1]))
                if x[0]=='b': return ('b',f(x[1]),f(x[2]))
                return ('c',(1,(x[1],k(x[2])))) if s.leq(t[1+1],x[2]) is False else ('a',g(x[1]),f(x[2]))
            return T(A,Sum(s.C,Prod(s.A,Y))), f
        Y,k=s.quot(t[1]); Z,m=s.quot(t[2])
        def f(x):
            w=[]
            while x[0]!='c':
                if x[0]=='a': w.append((0,x[1])); x=x[2]
                elif not s.leq(t[1],x[1]): w.append((1,k(x[1]))); x=x[2]
                else: w.append((2,m(x[2]))); x=x[1]
            return tuple(w), x[1]
        return Prod(Words(Sum(s.A,Y,Z)),s.C), f
class Lab:
    def val(s): return [Gam]
    def leq(s,x,y):
        if x=='c': return True
        if y=='c': return False
        return s.leq(x,y[1]) or s.leq(x,y[2]) or x[0]==y[0] and s.leq(x[1],y[1]) and s.leq(x[2],y[2])
    def quot(s,t):
        if t=='c': return Empty(), None
        Y,k=s.quot(t[1]); Z,m=s.quot(t[2])
        def f(x):
            if x=='c': return ('c',0)
            if x[0]!=t[0]: return ('b',f(x[1]),f(x[2]))
            return ('a',(0,k(x[1])),f(x[2])) if not s.leq(t[1],x[1]) else ('a',(1,m(x[2])),f(x[1]))
        return T(Sum(Y,Z),Unit()), f
LAB=Lab()
def rlab(rng,d): return 'c' if d==0 or rng.random()<.2 else (rng.choice('hk'),rlab(rng,d-1),rlab(rng,d-1))
def test_lab(rounds,seed,steps=5):
    st=nd=el=lost=pr=bad=big=0
    for r in range(rounds):
        rng=random.Random(seed+r); P=list({rlab(rng,rng.choice([2,3,4])) for _ in range(120)})
        X=LAB; cur=[(x,x) for x in P if x!='c']; v=srt([Gam])
        for _ in range(steps):
            if not cur: break
            cur.sort(key=lambda z:len(str(z[0]))); t=rng.choice(cur[:max(3,len(cur)//3)]) if rng.random()<.5 else rng.choice(cur)
            Y,f=X.quot(t[1]); nxt=[]
            for x,c in cur:
                a=LAB.leq(t[0],x)
                if X.leq(t[1],c):
                    if not a: bad+=1
                    continue
                el+=1
                try: nxt.append((x,f(c)))
                except AssertionError: lost+=1
            w=srt(Y.val()); st+=1
            if cS(w,v)>=0: nd+=1
            if w and cmpE(w[0][0],Gam)>=0: big+=1
            for _ in range(200):
                if nxt:
                    a,b=rng.choice(nxt),rng.choice(nxt)
                    pr+=1
                    if Y.leq(a[1],b[1]) and not LAB.leq(a[0],b[0]): bad+=1
            X,cur,v=Y,nxt,w
    return dict(steps=st,not_down=nd,not_below_Gam=big,elements=el,lost=lost,pairs=pr,order_wrong=bad)
if __name__=='__main__': print(test_lab(int(sys.argv[1]),int(sys.argv[2])))
