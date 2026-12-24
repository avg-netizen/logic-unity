"""lemma.py MAPFILE N: the link lemma on small names, from the maps printed by audit-closed/scratch/tab.c.
If x0->x1->x2, (x0,x1,x2,c,e,e')/3, (x0,x1,x2,e,n,n')/3 hold and e' <= n, then (x0,x1,x2,c,n,n')/3 holds."""
import sys,itertools as I
N=int(sys.argv[2]);maps={}
for line in open(sys.argv[1]):
    t=tuple(map(int,line.split()));maps.setdefault(t[0],[]).append(t[1:])
tot=bad=strict=conv=0
for x0 in range(N):
    F=maps.get(x0,[])
    for x1,x2 in I.combinations(range(x0+1,N),2):
        if not any(f[x0]==x1 and f[x1]==x2 for f in F): continue
        R={(f[x0],f[x1],f[x2]) for f in F if x2<f[x0]<f[x1]<f[x2]<N}
        for c,e,e1 in R:
            for a,n,n1 in R:
                if a==e and e1<=n:
                    tot+=1;strict+=e1<n
                    bad+=not any(x==c and y==n and z<=n1 for x,y,z in R) or (c,n,n1) not in R
print('N',N,'cases',tot,'with e\'<n',strict,'failures',bad)
