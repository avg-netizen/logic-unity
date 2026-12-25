"""gen37.py OUT: writes the 37 covered five-row tapes of zfc-iblp/scratch/cover5.txt as data for RoadIblpFive.lean:
tape, calls from D to the covering diagram, map, ladders."""
import re,sys,os
A=os.path.dirname(os.path.abspath(__file__))+'/../..'
sys.path.insert(0,A+'/matrix-tapes/scratch'); os.chdir(A+'/matrix-tapes/scratch')
from iblp import *
def op(X,n):
    if n==0 or piv(X[-1])==0: return X[:-1]
    return expandX(X,1)[:len(X)] if n==1 else expandX(X,n-1)
def path(X):
    Y=rd(DD); out=[]
    while Y!=X:
        assert key(X)<key(Y)
        if key(X)<=key(Y[:-1]): Y=Y[:-1]; out.append(0); continue
        n=1
        while key(op(Y,n))<key(X): n+=1; assert n<9
        Y=op(Y,n); out.append(n)
    return out
def ladder(X,R,a,l,f,N):
    e=f[a[-l-1]]; goal=f[a[-l]]; k=len(a)-l
    def rec(R,e,o):
        L,P,M=X[R-1]
        if len(P)<=L or P[-L-1]!=e or P[0]!=f[a[0]]: return None
        F={P[i]:P[i+L] for i in range(len(P)-L)}
        if any(F.get(f[a[i]])!=f[a[i+l]] for i in range(k-1)): return None
        o=o+[(e,R)]
        if any(F.get(x)!=y for x,y in o) or any(y not in M for x,y in o[:-1]): return None
        if P[-L]==goal: return [r for _,r in o] if len(P)==2*L else None
        if len(P)>=2*L: return None
        for c in range(R+1,N+1):
            r=rec(c,P[-L],o)
            if r: return r
    return rec(R,e,[])
out=[];mx=0
for line in open(A+'/zfc-iblp/scratch/cover5.txt'):
    if not line.startswith('NEW'): continue
    t,x,ph=re.match(r'NEW (\S+)  by  (.*?)  phi \((.*)\)',line).groups()
    P=[(tuple(map(int,r.split(','))),int(s)) for r,s in re.findall(r'\(([\d,]+)\)/(\d)',t)]
    X=[]
    for w in x.split():
        l,b=w[:-1].split('['); p=b.split(','); X.append((int(l),tuple(int(q.rstrip('*')) for q in p),tuple(int(q[:-1]) for q in p if '*' in q)))
    X=tuple(X); f=list(map(int,ph.split(',')))+[len(X)+1]
    S=[]
    for v,(r,l) in enumerate(P,1):
        a=r[:-1]; s=[f[v]]
        if l>=2 and len(a)==2*l: s=ladder(X,f[v],a,l,f,f[v+1]-1); assert s,(t,v)
        S.append(s)
    is_=path(X); mx=max(mx,len(is_),*map(len,S))
    out.append((P,is_,f,S))
print(len(out),'longest',mx,[o[1] for o in out][:6],max(max(o[1]) for o in out),[o[3] for o in out if any(len(s)>1 for s in o[3])][:3])
L=lambda s:'['+', '.join(map(str,s))+']'
open(sys.argv[1],'w').write(',\n'.join('  ⟨['+', '.join('(%s, %d)'%(L(r),l) for r,l in P)+'], '+L(i)+', '+L(f)+', ['+', '.join(map(L,S))+']⟩' for P,i,f,S in out)+'\n')
