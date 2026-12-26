"""Stack systems: the program for names (compose, supL) against a direct recursion.
Usage: stack.py SEED SECONDS. Ordinals below w^w: tuples of coefficients, index = exponent."""
import random,sys,time
from functools import lru_cache
sys.setrecursionlimit(100000)
def norm(a):
    a=list(a)
    while a and a[-1]==0:a.pop()
    return tuple(a)
def key(a):return (len(a),a[::-1])
def le(a,b):return key(a)<=key(b)
def mx(l):return max(l,key=key)
def add(a,b):
    if not b:return a
    k=len(b)-1
    if len(a)<=k:return b
    return norm(tuple(b[:k])+(a[k]+b[k],)+tuple(a[k+1:]))
def pw(k,n=1):return (0,)*k+(n,)
# ---- the program: sup of the sums along the paths of a finite graph
def supL(E,s,t):
    """E: edges (a,weight,b); the sums are taken from s to t, left to right. None: no path."""
    def reach(E,x,back=False):
        R={x};ch=True
        while ch:
            ch=False
            for a,w,b in E:
                if back:a,b=b,a
                if a in R and b not in R:R.add(b);ch=True
        return R
    F,B=reach(E,s),reach(E,t,True)
    if t not in F:return None
    E=[e for e in E if e[0] in F and e[2] in B]
    K=max([len(w)-1 for a,w,b in E if w],default=None)
    if K is None:return ()
    top=[e for e in E if len(e[1])-1==K];low=[e for e in E if len(e[1])-1<K]
    for a,w,b in top:
        if a in reach(E,b):return pw(K+1)
    best={s:0}
    for _ in range(4*len(E)+4):
        for a,w,b in E:
            if a in best:
                v=best[a]+(w[K] if len(w)-1==K else 0)
                if v>best.get(b,-1):best[b]=v
    N=best[t];c=[]
    for a,w,b in top:
        if best[a]+w[K]==N:
            q=supL(low,b,t)
            if q is not None:c.append(add(norm(w[:K]),q))
    return add(pw(K,N),mx(c))
class Sys:
    """rules[(p,X)] = ('0',) | ('=',q,u) | ('+',q,u) | ('L',q,u,v,w). States 0..n-1; 'z' is the exit with rank 0."""
    def __init__(S,n,rules):S.n,S.rules,S.f={},rules,{};S.n=n
    def letter(S,p,X):
        """{exit: c}: rank = max over exits i of r_i + c_i"""
        if p=='z':return {'z':()}
        if (p,X) in S.f:return S.f[p,X]
        r=S.rules[p,X]
        if r[0]=='0':o={'z':()}
        elif r[0] in '=+':
            o=S.word(r[1],r[2])
            if r[0]=='+':o={i:add(c,(1,)) for i,c in o.items()}
        else:
            _,q,u,v,w=r
            # nodes: ('w',j) after the block v^m read from the top; edges run from the bottom to the top
            E=[];st=S.word(q,u);seen=set();todo=list(st)
            for j,c in st.items():E.append((('v',j),c,'end'))
            while todo:
                j=todo.pop()
                if j in seen:continue
                seen.add(j)
                for i,c in S.word(j,v).items():E.append((('v',i),c,('v',j)));todo.append(i)
                for i,c in S.word(j,w).items():E.append((('x',i),c,('v',j)))
            o={}
            for i in list(range(S.n))+['z']:
                q=supL(E,('x',i),'end')
                if q is not None:o[i]=q
        S.f[p,X]=o;return o
    def word(S,p,z):
        if p=='z' or not z:return {p:()}
        o={}
        for j,c in S.letter(p,z[0]).items():
            for i,d in S.word(j,z[1:]).items():
                s=add(d,c)
                if i not in o or le(o[i],s):o[i]=s
        return o
    def name(S,p,z):return mx(S.word(p,z).values())
# ---- directly, by the rules; the supremum is read off from the first M entries
def direct(S,M):
    @lru_cache(None)
    def rk(p,z):
        if not z:return ()
        r=S.rules[p,z[0]];y=z[1:]
        if r[0]=='0':return ()
        if r[0]=='=':return rk(r[1],r[2]+y)
        if r[0]=='+':return add(rk(r[1],r[2]+y),(1,))
        _,q,u,v,w=r
        g=[];b=()
        for m in range(M+1):
            b=mx([b,rk(q,u+v*m+w+y)]);g.append(b)
        a,b=g[M//2],g[M]
        if a==b:return b
        d=len(b);a=a+(0,)*(d-len(a))
        k=max(i for i in range(d) if a[i]!=b[i])
        return norm((0,)*(k+1)+((b[k+1] if k+1<d else 0)+1,)+b[k+2:])
    return rk
def rand(R,n,L):
    """letters 0..L-1; a rule for X uses smaller letters only, so all calls end"""
    ru={}
    for X in range(L):
        for p in range(n):
            wd=lambda k:tuple(R.randrange(X) for _ in range(R.randrange(k+1))) if X else ()
            t=R.random()
            if t<.05:ru[p,X]=('0',)
            elif t<.2:ru[p,X]=('=',R.randrange(n),wd(3))
            elif t<.45 or X==0:ru[p,X]=('+',R.randrange(n),wd(3))
            else:ru[p,X]=('L',R.randrange(n),wd(2),wd(3),wd(2))
    return Sys(n,ru)
if __name__=='__main__':
    seed,sec=int(sys.argv[1]),float(sys.argv[2]);R=random.Random(seed);t0=time.time();ns=nc=bad=0;big={}
    while time.time()-t0<sec:
        S=rand(R,R.choice([1,2,3]),R.choice([2,3,4]));rk=direct(S,14);ns+=1
        L=max(X for _,X in S.rules)+1
        for _ in range(6):
            z=tuple(R.randrange(L) for _ in range(R.randrange(1,4)));p=R.randrange(S.n)
            a,b=S.name(p,z),rk(p,z);nc+=1;big[len(a)]=big.get(len(a),0)+1
            if a!=b:
                bad+=1
                if bad<4:print('DIFF',S.rules,p,z,a,b)
    print('systems',ns,'elements',nc,'differences',bad,'by length of the normal form',sorted(big.items()))
