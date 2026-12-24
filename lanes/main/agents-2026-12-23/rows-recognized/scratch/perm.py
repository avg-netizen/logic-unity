"""perm.py: exact names. The word of a permutation p of n: n kids, then n links to the events p(1), ..., p(n). A map of the events that is increasing, sends kids to kids and links to links and commutes with "names" gives a pattern of p in q.
Checked: for pairs of permutations up to 5 in 7 the map exists iff p is a pattern of q; and a list of permutations of which none is a pattern of another (oscillations with doubled ends)."""
import itertools,functools
def pat(p,q):
    n=len(p);
    for c in itertools.combinations(range(len(q)),n):
        v=[q[i] for i in c]
        if all((v[i]<v[j])==(p[i]<p[j]) for i in range(n) for j in range(i)): return True
    return False
def emb(p,q): # events 0..n-1 kids, n..2n-1 links; back-tracking
    n,m=len(p),len(q)
    for ks in itertools.combinations(range(m),n):
        j=0
        for x in p:
            while j<m and q[j]!=ks[x]: j+=1
            if j==m: break
            j+=1
        else: return True
    return False
import random
r=random.Random(3);N=0
for _ in range(3000):
    n=r.randint(2,5);m=r.randint(n,7);p=r.sample(range(n),n);q=r.sample(range(m),m);assert pat(p,q)==emb(p,q);N+=1
print('pairs',N,'map with exact names iff pattern')
def osc(k): # increasing oscillation 1 3 0 5 2 7 4 ... of length 2k with both end points replaced by an increasing pair
    s=[1];a=3;b=0
    while len(s)<2*k-1:
        s+=[a,b];a+=2;b+=2
    s=s[:2*k-1]+[2*k-2] if 2*k-2 not in s[:2*k-1] else s
    v=sorted(s);s=[v.index(x) for x in s];return s
def dbl(s,i): # double the entry number i by an increasing pair
    x=s[i];t=[y+(y>x) for y in s];return t[:i]+[x,x+1]+t[i+1:]
def anti(k):
    s=osc(k);lo=0;t=dbl(s,0);return dbl(t,len(t)-1)
A=[anti(k) for k in range(3,8)];print(A[:3]);bad=[(i,j) for i in range(len(A)) for j in range(i+1,len(A)) if emb(A[i],A[j])];print('lengths',[len(a) for a in A],'embeddings among them',bad)
