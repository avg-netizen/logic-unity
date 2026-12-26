"""Is every normal-form term below the value of (0,N) the value of a call?  Small terms, words of length <= L."""
import sys, itertools
from ladder import *
def size(t): return sum(1+size(s[1]) for s in t)
def terms(k,memo={}):
    if k==0: return [()]
    if k in memo: return memo[k]
    out=[]
    for a in range(1,k+1):
        for i in (0,1):
            for X in terms(a-1):
                s=((i,X),)
                if not nf1((i,X)): continue
                for R in terms(k-a):
                    if R and cmp(s,(R[0],))<0: continue
                    out.append(s+R)
    memo[k]=out; return out
def nf1(s): return s[0]==1 or all(cmp(Y,s[1])<0 for Y in G(s[1],[]))
def allnf(t): return all(nf1(s) and allnf(s[1]) for s in t)
def std(x,N,m):
    w=(0,N)
    while w>x:
        if w[-1]==0: y=w[:-1]
        else:
            n=1
            while True:
                y=step(w,n,m)
                if y>=x or len(y)>len(x)+40: break
                n+=1
        if y<x: return False
        w=y
    return w==x
def words(N,m,L):
    """standard words up to length L, letter by letter: an initial part of a standard word is standard"""
    lay=[(0,)]; al=[(0,)]
    for r in range(L-1):
        nl=[]
        for w in lay:
            for a in range(0,w[-1]+N+1):
                x=w+(a,)
                if x<(0,N) and std(x,N,m): nl.append(x)
        lay=nl; al+=nl
    return al
if __name__=="__main__":
    N,m,L,K=[int(x) for x in sys.argv[1:]]
    W=words(N,m,L); V={}
    top=arg(forest((0,N)),m); dbl=0; nn=0
    for w in W:
        v=arg(forest(w),m); dbl+=v in V; V[v]=w; nn+=not allnf(v)
    W.sort(); wrong=sum(cmp(arg(forest(a),m),arg(forest(b),m))>=0 for a,b in zip(W,W[1:]))
    T=[t for k in range(1,K+1) for t in terms(k) if all(s[0]==0 for s in t) and cmp(t,top)<0]
    mi=[t for t in T if t not in V]
    print("N",N,"m",m,"words",len(W),"order wrong",wrong,"not normal",nn,"terms",len(T),"missing",len(mi),[show(t) for t in mi[:6]])
