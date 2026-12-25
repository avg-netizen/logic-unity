"""Limit system.  Letters: x_i -> i (1..99), Y_k -> 100+k, middle letter mu=99 (loop closed with x1..).
sigma_i: Artin on x's, fixes Y, mu.   b: x1->Y0 x1 Y0^-1; Y0-> K Y0^-1 Y1 Y0 K^-1; Y1-> Y0 x1 Y0 x1^-1 Y0^-1; mu-> K mu K^-1, K=[Y0,x1].
sh: x_i->x_{i+1}, Y_k-> x1^-1 Y_{k+1} x1, mu -> x1^-1 mu x1 ; sh(phi)(x1)=x1, sh(phi)(Y0)=x1 sh(phi(mu)-conjugation) ... """
import random,sys,collections
MU=99
def red(it):
    o=[]
    for x in it:
        if o and o[-1]==-x:o.pop()
        else:o.append(x)
    return o
def inv(w):return [-x for x in reversed(w)]
Y=lambda k:100+k
K=[Y(0),1,-Y(0),-1]
class E:  # endomorphism given on letters by function; kappa = conjugator for the middle
    def __init__(s,f,k):s.f=f;s.k=k;s.m={}
    def L(s,a):
        if a not in s.m:s.m[a]=red(s.f(a))
        return s.m[a]
    def __call__(s,w):
        o=[]
        for x in w:
            for y in (s.L(x) if x>0 else inv(s.L(-x))):
                if o and o[-1]==-y:o.pop()
                else:o.append(y)
        return o
def sig(i,e):
    def f(a):
        if e>0:return [i,i+1,-i] if a==i else [i] if a==i+1 else [a]
        return [i+1] if a==i else [-(i+1),i,i+1] if a==i+1 else [a]
    return E(f,[])
def bf(a):
    if a==1:return [Y(0),1,-Y(0)]
    if a==Y(0):return K+[-Y(0),Y(1),Y(0)]+inv(K)
    if a==Y(1):return [Y(0),1,Y(0),-1,-Y(0)]
    if a==MU:return K+[MU]+inv(K)
    return [a]
def bi(a):
    y1=[-1,Y(1),1];X=inv(y1)+[1]+y1
    if a==1:return X
    if a==Y(0):return y1
    if a==Y(1):return [Y(1),Y(0),-Y(1)]
    if a==MU:
        # b^-1(K)=[A,X], mu -> b^-1(K)^-1 mu b^-1(K)
        k=red(y1+X+inv(y1)+inv(X));return inv(k)+[MU]+k
    return [a]
B,Bi=E(bf,K),E(bi,None)
def shw(w):
    o=[]
    for x in w:
        a=abs(x)
        r=[a+1] if a<MU else [-1,MU,1] if a==MU else [-1,a+1,1]
        o+=r if x>0 else inv(r)
    return red(o)
def sh(phi):
    # phi(mu)=k mu k^-1
    w=phi.L(MU);i=w.index(MU);k=w[:i];sk=shw(k)
    def f(a):
        if a==1:return [1]
        if a<MU:return shw(phi.L(a-1))
        if a==MU or a==Y(0):return [1]+sk+[-1,a,1]+inv(sk)+[-1]
        return [1]+shw(phi.L(a-1))+[-1]
    return E(f,None)
def comp(*l):
    def f(a):
        w=[a]
        for p in reversed(l):w=p(w)
        return w
    return E(f,None)
s1,s1i=sig(1,1),sig(1,-1)
C=comp(B,s1,sh(Bi));Ci=comp(sh(B),s1i,Bi)
def name(w):return ' '.join((('x%d'%abs(x)) if abs(x)<MU else 'm' if abs(x)==MU else 'Y%d'%(abs(x)-100))+("'" if x<0 else '') for x in w)
if __name__=="__main__":
    for a in (1,2,3,MU,Y(0),Y(1),Y(2),Y(3)):
        for p,q in ((B,Bi),(C,Ci)):
            assert p(q([a]))==[a]==q(p([a])),(a,p(q([a])))
    # LD test: c*(1*1) etc
    print('c(x1)=',name(C([1])));print('c(x2)=',name(C([2])));print('c(Y0)=',name(C([Y(0)])));print('c(Y1)=',name(C([Y(1)])));print('c(Y2)=',name(C([Y(2)])))
    random.seed(int(sys.argv[1]));L=int(sys.argv[2]);T=int(sys.argv[3]);use=sys.argv[4]
    P=B if use=='b' else C;Pi=Bi if use=='b' else Ci
    gens=[];p,pi=P,Pi
    for i in range(4):gens+=[p,pi];p,pi=sh(p),sh(pi)
    gens+=[sig(i,e) for i in range(1,5) for e in (1,-1)]
    cnt=collections.Counter();ex={}
    for t in range(T):
        w=[1];h=[]
        for _ in range(random.randint(1,L)):
            j=random.randrange(len(gens));w=gens[j](w);h.append(j)
            if len(w)>20000:break
            # pattern U Y0 x1 next
            i=0
            while i<len(w) and abs(w[i])>Y(0):i+=1
            if i+2<len(w) and w[i]==Y(0) and w[i+1]==1:
                k=name([w[i+2]]);cnt[k]+=1
                if k not in ex:ex[k]=(list(reversed(h)),name(w[:14]))
    print(cnt);print(ex)
