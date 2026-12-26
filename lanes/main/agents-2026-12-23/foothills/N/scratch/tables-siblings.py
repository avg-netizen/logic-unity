# Chains grow with the number of copies beside each other, already for the cycle 0 > 1 > 2 > 0 and the start 3 2 3.
# 1. A game with two rows that change places gives a plan for a long chain, K = further copies that a leaf of kind 0 makes.
# 2. The plan is carried out in the real system: every member is made by a leaf that passes (a copy of) the one before; each call is checked.
# usage: tables-siblings.py START K [LETTERS [v] [g]] (table: leaves of kind 1, 2, 3 pass kind 1, 2, 0)
import sys
import heapq
sys.setrecursionlimit(20000)
P={1:1,2:2,3:0}; NX={1:0,2:1,0:2}
def show(R): return ''.join(str(k)+('('+show(X)+')' if X else '') for k,X in R)
def less(X):
    if not X: return
    Q=X[:-1]; k,Z=X[-1]; yield Q
    for Y in less(Z): yield Q+((k,Y),)
def spots(R,i,j,K):
    for u,(k,X) in enumerate(R):
        if k>=j+1:
            yield R[:u]
            for Y in less(X): yield R[:u]+((k,Y),)*K
        if k==i: yield from spots(X,i,j,K)
def plan(C,S,i,K):
    done={}
    def rec(x):
        if x in done: return done[x]
        C,S,i=x; j=NX[i]; best=(0,None)
        for T in sorted(set(spots(C,i,j,K)),key=show):
            b=1+rec((S+((i,T),)*K,T,j))[0]
            if b>best[0]: best=(b,T)
        done[x]=best; return best
    rec((C,S,i)); out=[]; x=(C,S,i)
    while done[x][1] is not None:
        T=done[x][1]; C,S,i=x; j=NX[i]; out.append((j,T)); x=(S+((i,T),)*K,T,j)
    return out
# the real system: word of (height, kind, member number or 0)
def rowtree(w,i,j,h):
    ks=[u for u in range(i,j) if w[u][0]==h]
    return tuple((w[u][1],rowtree(w,u+1,ks[a+1] if a+1<len(ks) else j,h+1)) for a,u in enumerate(ks))
def moves(w,side):
    N=len(w)-1; h,i,_=w[N]; v=w[:N]; yield v,None
    if i==0:
        if h>0:
            a=max(u for u in range(N) if w[u][0]<h); yield v+v[a:]*side,None
        return
    c=h; a=N-1; d=0
    while c>0:
        while w[a][0]>=c: a-=1
        if w[a][1]!=P[i]: break
        d=max(d,w[a][2]); c-=1
    s=N
    while s>0 and w[s-1][0]>=c: s-=1
    r=N
    while r>0 and w[r-1][0]>=h: r-=1
    y=v
    for t in range(2):  # one or two nested copies
        y+=((h+t*(h+1-c),i-1,d+1),)+tuple((x+(t+1)*(h+1-c),k,l) for x,k,l in v[s:])
        yield y,(d+1,i-1,r,N,h)
def dist(y,T,n):  # how far the rows on the path of y are from the row T that is wanted; long words last
    best=99; N=len(y); h=y[-1][0] if y else 0
    for g in range(h,-1,-1):
        r=N
        while r>0 and y[r-1][0]>=g: r-=1
        R=rowtree(y,r,N,g); e=0
        while e<len(R) and e<len(T) and R[e]==T[e]: e+=1
        best=min(best,2*(len(T)-e)+(h-g))
        if g and any(y[u][2]==n and y[u][0]==g-1 for u in (r-1,)): break
    return 3*best+len(y)/8
def main():
    st,K=sys.argv[1],int(sys.argv[2]); R=tuple((int(c),()) for c in st)
    pl=plan(R[:-1],R[:-1],R[-1][0]-1,K); print(*[f'{j}:{show(T)}' for j,T in pl]) if 'v' in sys.argv[4:] else None; print('start',st,'K',K,'planned chain',1+len(pl),flush=True)
    w0=tuple((0,int(c),0) for c in st); far=[0]
    def go(w,z):  # carry out the plan from member z on; for each member try one nested copy, then two
        far[0]=max(far[0],z+1)
        if z==len(pl): return [(w,1)]
        j,T=pl[z]; n=z+1; seen={w:None}; todo=[(0,0,w)]; tick=0
        while todo and len(seen)<CAP:
            x=heapq.heappop(todo)[2]
            if not x: continue
            hits=[]
            for y,e in moves(x,K):
                if e and e[0]>=n+1 and e[1]==j and rowtree(x,e[2],e[3],e[4])==T: hits.append(y); continue
                if y not in seen and len(y)<=len(w)+LIM:
                    seen[y]=x; tick+=1; heapq.heappush(todo,(dist(y,T,n) if GUIDE else 0,tick,y))
            if hits:
                c=1
                while x is not None: x=seen[x]; c+=1
                for y in hits:
                    r=go(y,z+1)
                    if r: return [(w,c)]+r
                return None
        return None
    for y,e in list(moves(w0,K))[1:]:
        r=go(y,0)
        if r:
            w=r[-1][0]; print('carried out: chain of',1+len(pl),'members, longest chain by the labels',max(l for _,_,l in w),',',1+sum(c-1 for _,c in r[:-1]),'calls, words up to',max(len(x) for x,_ in r),'letters'); return
    print('not carried out; came to member',far[0])
CAP=400000
GUIDE='g' in sys.argv[4:]
LIM=int(sys.argv[3]) if len(sys.argv)>3 else 40
main()
