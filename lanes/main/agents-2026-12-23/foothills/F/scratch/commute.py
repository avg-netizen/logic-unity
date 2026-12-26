# Two commuting maps f = +1, g = +theta on {n + m theta}: patterns on 2 and 3 points, for several theta,
# and for the widened structure (each point replaced by two points one after the other).
import itertools, math
def pats(theta,copies,N,s):
    P=[(n+m*theta,c,n,m) for n in range(N) for m in range(N) if n+m*theta<LIM for c in range(copies)]
    P.sort(); out=set()
    for c in itertools.combinations(P,s):
        e=[]
        for i,a in enumerate(c):
            for j,b in enumerate(c):
                if a[1]==b[1]:
                    d=(b[2]-a[2],b[3]-a[3])
                    if d in ((1,0),(0,1),(1,1),(2,0),(0,2),(3,0)): e.append((i,j,d))
        out.add(tuple(e))
    return out
LIM=11; N=30
A={}
for name,t in [('sqrt2',math.sqrt(2)),('sqrt3',math.sqrt(3)),('pi-1',math.pi-1),('1/sqrt2',1/math.sqrt(2))]:
    A[name]={(c,s):pats(t,c,N,s) for c in (1,2) for s in (2,3)}
    print(name,{k:len(v) for k,v in A[name].items()},'widened equal:',A[name][1,2]==A[name][2,2],A[name][1,3]==A[name][2,3])
for a,b in itertools.combinations(A,2):
    print(a,b,'two points equal:',A[a][1,2]==A[b][1,2],' three points: only first',len(A[a][1,3]-A[b][1,3]),'only second',len(A[b][1,3]-A[a][1,3]))
