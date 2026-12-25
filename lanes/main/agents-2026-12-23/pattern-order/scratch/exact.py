# (A law speaks of 3 points; with the originals and a, c, d these are at most 6 points, and a step restricts to subsets. So K = 6 proves it for all patterns of order N.)
# exact.py N K: for every pattern with at most K points and every step R / T+ : the step is exact. That is:
# (1) old points keep exactly their relations; (2) the copies have among themselves exactly the relations of the originals; (3) for z below the source a: z <=_m y' iff z <=_m y;
# (4) T+ (place d, a <=_h d): for a <= z < d: z <=_m y'' iff z <=_m d, m <= h-1, a <=_m y; (5) y' <=_m w for old w >= place iff y <=_m c, m<k (T+: also m<=h-2), and place <=_m w;
# (6) the result satisfies the laws without any closing.
import sys
N,K=int(sys.argv[1]),int(sys.argv[2])
def laws(n,r):
    for m in range(1,N+1):
        for x in range(n):
            for y in range(x+1,n):
                if (x,y) in r[m] and m>1 and (x,y) not in r[m-1]: return False
                for z in range(y+1,n):
                    if (x,y) in r[m] and (y,z) in r[m] and (x,z) not in r[m]: return False
                    if (x,z) in r[m] and (m==1 or (y,z) in r[m-1]) and (x,y) not in r[m]: return False
    return True
def pats(n):
    if n==1: yield tuple(frozenset() for _ in range(N+1)); return
    j=n-1
    for r in pats(n-1):
        def go(m,cur):
            if m>N: yield tuple(cur); return
            base=[i for i in range(j) if m==1 or (i,j) in cur[m-1]]
            for p in [None]+base:
                a=set() if p is None else {p}|{i for i in range(j) if (i,p) in r[m]}
                if not a<=set(base): continue
                if any((x,y) not in r[m] for x in a for y in base if y>x): continue
                yield from go(m+1,cur+[r[m]|{(x,j) for x in a}])
        yield from go(1,[frozenset()])
cnt=[0,0,0]
for n in range(2,K+1):
    for r in pats(n):
        cnt[0]+=1
        lev=lambda x,y: max([m for m in range(1,N+1) if (x,y) in r[m]],default=0)
        for a in range(n):
            for c in range(a+1,n):
                k=lev(a,c)
                if not k: continue
                for d in range(a,n):
                    h=lev(a,d) if d>a else 0
                    if d>a and h<2: continue
                    for bits in range(1,1<<(c-a)):
                        Y=[a+t for t in range(c-a) if bits>>t&1]; q=len(Y); f=lambda x: x if x<d else x+q
                        new=[set() for _ in range(N+1)]; top=k-1 if d==a else min(k-1,h-2)
                        for m in range(1,N+1):
                            for (x,y) in r[m]: new[m].add((f(x),f(y)))
                            for i,y in enumerate(Y):
                                for i2 in range(i+1,q):
                                    if (y,Y[i2]) in r[m]: new[m].add((d+i,d+i2))
                                for z in range(a):
                                    if (z,y) in r[m]: new[m].add((z,d+i))
                                if d>a and m<=h-1 and (y==a or (a,y) in r[m]):
                                    for z in range(a,d):
                                        if (z,d) in r[m]: new[m].add((z,d+i))
                                if m<=top and (y,c) in r[m]:
                                    for w in range(d,n):
                                        if w==d or (d,w) in r[m]: new[m].add((d+i,f(w)))
                        cnt[1]+=1
                        if not laws(n+q,new):
                            cnt[2]+=1
                            if cnt[2]<6: print('law fails',n,[sorted(x) for x in r[1:]],'a c d k h',a,c,d,k,h,'Y',Y)
print('N',N,'K',K,'patterns %d, steps %d, not exact %d'%tuple(cnt))
