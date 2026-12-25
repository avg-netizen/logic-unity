# classes.py: for each of the 85, the runs against the classes Tri, Seated-free tests Colored, Packed, Script, and every ranked one-row change of the run (a tape X[:c]+[r] with a derivation that reaches the run tape).
import sys,itertools
from rules import *
import script
fe=lambda t,k: t[len(t)-k] if 0<len(t)-k<len(t) or len(t)-k==0 else 0
hd=lambda r:r[0][0]; cl=lambda r: fe(r[0],r[1]+2)
def nice(r):
    t,l=r
    return (len(t)==5 and t[:3]==(0,1,2) and l==2) or (len(t)==6 and t[:3]==(0,1,2) and t[3]>=3 and l==3) or (t[0]>=3 and not(len(t)%2==1 and len(t)>3))
def colored(P):
    if not all(nice(r) for r in P if fe(r[0],2)>=3): return False
    m=max(max(r[0]) for r in P)+2; p=list(range(m)); act=set()
    def f(x):
        while p[x]!=x: x=p[x]
        return x
    ne=[]
    for r in P:
        act.add(fe(r[0],3) if hd(r)<3 else cl(r))
        if hd(r)>=3:
            for x in r[0]:
                if x<cl(r):
                    j=r[0].index(x)+r[1]; d=r[0][j] if j<len(r[0]) else 0
                    p[f(x)]=f(d)
                    if d!=cl(r): ne.append(x)
    A={f(x) for x in act}
    return all(f(x) not in A for x in ne)
def packed(P):
    R=set(P)
    for t,l in P:
        if len(t)>4:
            if len(t)!=5 or l!=2: return False
            h,c=t[0],t[1]
            if t!=(h,c,c+1,c+2,c+3) or ((h,c,c+1),1) not in R or ((h,c,c+1,c+2),1) not in R: return False
            if any(len(u[0])<=4 and c<cl(u)<=c+2 for u in P): return False
    return True
def okrow(r,i):
    t,l=r
    if t[0]>=3 or i==2: return True
    return t[:3]==(0,1,2) or t==(2,i-1,i,i+1)
def cands(c): # rows for address c+1
    i=c+1
    for n,l in ((2,1),(3,2),(4,3),(5,3),(6,4)):
        for q in itertools.combinations(range(0,i),n):
            if q[0] in(1,) or (q[0]==0 and q[:3]!=(0,1,2)) or (q[0]==2 and n>2): continue
            yield (q+(i,i+1),l)
def reach2(X,T,lim=400):
    n=0
    while True:
        c=0
        while c<min(len(X),len(T)) and X[c]==T[c]: c+=1
        if c==len(T): return n
        if c==len(X) or c<2: return None
        X=call(X[:c+1],len(T)); n+=1
        if n>lim: return None
if __name__=='__main__':
    O=[l.split(None,3)[3].strip() for l in open('open85.txt')]; N,R,V=map(int,sys.argv[1:4]); seen={}
    for t in O:
        P=parse(t); hit=None
        for k in range(N+1):
            if len(P)>R or len(P)<=4: break
            if stable(P):
                for n,f in (('Colored',colored),('Packed',packed),('Script',lambda P:script.tape(P) is not None)):
                    if f(P): hit=(n,k,show(P)); break
                if hit: break
                if len(P)<=V:
                    for c in range(4,len(P)):
                        if not all(okrow(P[i],i+1) for i in range(c)): break
                        for r in cands(c):
                            if r==P[c]: continue
                            X=P[:c]+[r]
                            key=show(X)
                            if key not in seen: seen[key]=stable(X) and script.tape(X) is not None
                            if seen[key]:
                                q=reach2(X,P)
                                if q is not None: hit=('under Script',k,show(P),key,q); break
                        if hit: break
                if hit: break
            if rule(P) in(1,4): break
            P=call(P)
        print(t[22:],'|',hit,flush=True)
