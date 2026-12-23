"""Port of RawBLP.lean (copied, case, M) to Python, for experiments on chains of transient calls."""
import random,itertools,sys
base=(((0,1,2),1),((0,1,2,3),1))
def fe(t,k): 
    i=max(len(t)-k,0); return t[i] if i<len(t) else 0
def apE(t,l,x):
    if fe(t,l+1)<x: return None
    if x<(t[0] if t else 0): return x
    if x<fe(t,l+2):
        if x in t:
            j=t.index(x)+l; return t[j] if j<len(t) else 0
        return None
    return fe(t,2)+x-fe(t,l+2)
def ap(s,t,l):
    if len(t)<l+2 or fe(t,l+2)==0: return None
    r=[apE(t,l,x) for x in s]
    return None if None in r else tuple(r)
def copied(p):
    if len(p)==2 or not p: return None
    t,l=p[-1]
    if len(t)<l+2 or fe(t,l+2)<1: return None
    a=fe(t,l+2);b=fe(t,l+1)
    out=[]
    for r in p[a-1:][:max(b-a,0)]:
        q=ap(r[0],t,l)
        if q is None: return None
        out.append((q,r[1]))
    return p[:-1]+tuple(out)
def case(p):
    if len(p)==2: return 'zero'
    if copied(p) is None: return 'del'
    s,l=p[-1]
    if s[:3]==(0,1,2) and len(s)==6 and l==3: return 'limit'
    if s[:3]==(0,1,2) and len(s)==5: return 'successor'
    return 'M'
def suitable(s): return len(s)>3 and len(s)%2==1
def chain(p,lo,f,x):
    r=[]
    while f>0 and lo<x:
        r.append(x); x=fe(p[x-1][0] if 0<=x-1<len(p) else (),3); f-=1
    return r+[x]
def fullcomp(p,i):
    if not(0<=i-1<len(p)): return p
    s,l=p[i-1]
    T=sorted(chain(p,s[l-1] if l>=1 else s[0],s[l],s[l])[1:][:-1])
    u=len(T)
    if u==0: return p
    T=tuple(T)
    return p[:i-1]+tuple((s[:l]+T[:r+1]+s[l:][:-1]+tuple(range(i+1,i+1+r+1)),l+r+1) for r in range(u))+((s[:l]+T+s[l:][:-1]+tuple(range(i+1,i+1+u+1)),l+u),)+tuple((tuple(x+u if i<x else x for x in r[0]),r[1]) for r in p[i:])
def M(p):
    q=copied(p); c=q
    for k in reversed(range(len(c))):
        if suitable(c[k][0]): q=fullcomp(q,k+1)
    return q
def steps(n):
    if n%2: return [(n-1)//2]
    if n==4: return [1]
    return [n//2,n//2-1]
def randrow(i,rng,lowp=0.5):
    # one-based index i: entries strictly increasing, last two i,i+1
    k=rng.randint(1,min(i,6)) if rng.random()<.7 else rng.randint(1,i)
    if i<1: raise 0
    s=tuple(sorted(rng.sample(range(0,i),min(k,i))))
    if rng.random()<lowp and i>=4:
        s=tuple(sorted(set((0,1,2))|set(s)))
    s=s+(i,i+1)
    return (s,rng.choice(steps(len(s))))
def rand(n,rng,lowp=.5):
    p=base
    for i in range(3,n+1): p=p+(randrow(i,rng,lowp),)
    return p
def mchain(p,cap=60,maxlen=4000):
    L=[len(p)]
    while case(p)=='M' and len(L)<cap and len(p)<maxlen:
        p=M(p);L.append(len(p))
    return L
