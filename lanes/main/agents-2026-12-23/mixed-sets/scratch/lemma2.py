"""lemma2.py MAPFILE N: the link lemma again, for any c < e (c need not lie above x2) and for n' beyond the table: a map with f(x2) >= N gives the row with every n' >= f(x2).
p(e') is computed too: "raised" counts the cases with p(e') < n'. Printed: the first cases with e' < n."""
import sys,itertools as I
N=int(sys.argv[2]);maps={}
for line in open(sys.argv[1]):
    t=tuple(map(int,line.split()));maps.setdefault(t[0],[]).append(t[1:])
print('value for "beyond the table":',max(max(f) for F in maps.values() for f in F))
tot=less=bad=0;ex=[]
for x0 in range(N):
    F=maps.get(x0,[])
    for x1,x2 in I.combinations(range(x0+1,N),2):
        if not any(f[x0]==x1 and f[x1]==x2 for f in F): continue
        R={(f[x0],f[x1],f[x2]) for f in F if f[x0]<f[x1]<N and f[x1]>x2}
        for c,e,e1 in R:
            for a,n,n1 in R:
                if a==e and e1<=n:
                    tot+=1;less+=e1<n
                    ok=any(x==c and y==n and z<=n1 for x,y,z in R)
                    bad+=not ok
                    if e1<n: ex.append(((x0,x1,x2),(c,e,e1),(e,n,n1)))
print('N',N,'cases',tot,"with e'<n",less,'failures',bad,ex[:6])
