"""Ordinals below w^w with w^k[n] = w^(k-1)*n (w[n] = n): length of the play with fixed answer n; the name from two plays."""
import itertools
def length(a,n):
    a=list(a);c=0
    while any(a):
        k=next(i for i,x in enumerate(a) if x);a[k]-=1;c+=1
        if k:a[k-1]+=n
    return c
def name(play):
    s=play(0);n=s+1;v=play(n);b=[]
    while v:b.append(v%n);v//=n
    return tuple(b[k]-(b[k+1] if k+1<len(b) else 0) for k in range(len(b)))
bad=t=0
for d in range(1,5):
    for a in itertools.product(range(4 if d<4 else 3),repeat=d):
        if a[-1]==0:continue
        if sum(a)*(sum(a)+2)**(d-1)>200000:continue
        t+=1;bad+=name(lambda n:length(a,n))!=a
print('names',t,'wrong',bad)
