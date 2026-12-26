import sys
sys.path.insert(0,'/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/foothills/B/scratch')
from ladder import step
# forests as tuples of (jump, content), as in RoadFootGamma.lean
def f(w):
    def go(i,b):
        out=[]
        while i<len(w) and w[i]>b:
            x=w[i]; S,k=go(i+1,x); out.append((x-b,S)); i=k
        return tuple(out),i
    return go(0,-1)[0]
def tow(S,k): return S if k==0 else S+((1,tow(S,k-1)),)
def tw(S,R,k): return S+((2,R if k==0 else R+((1,tw(S,R,k-1)),)),)
def c(Z,k):
    S,(j,X)=Z[:-1],Z[-1]
    if not X: return S if j==1 else tow(S,k)
    if X[-1]==(1,()): return S+((j,X[:-1]),)*(k+1)
    if j==2 and X[-1]==(2,()): return tw(S,X[:-1],k)
    return S+((j,c(X,k)),)
def run(L):
    lay=[(0,)]; n=0
    for _ in range(L):
        for w in lay:
            for k in range(4):
                a=step(w,k+1,1); b=c(f(w),k); n+=1
                if f(a)!=b: print("differs",w,k,a); return
        lay=[w+(a,) for w in lay for a in range(w[-1]+3) if max(f(w+(a,)) and jumps(w+(a,)))<=2]
    print("calls compared",n,"length <=",L)
def jumps(w):
    o=[]
    for i in range(len(w)):
        p=[w[q] for q in range(i) if w[q]<w[i]]; o.append(w[i]-(p[-1] if p else -1))
    return o
run(int(sys.argv[1]))
