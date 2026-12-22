"""Exact obstruction for the -142/17 fibre on the 82 mod 576 row."""
from collections import Counter, defaultdict
from counts import F, count, show, words, y, ceil

K = 3200
H = 6
U = 2084
MOD = 3**(H+1)
CUT = 15
R = F(2*K,K-17)
assert (K-17)*9 >= 8*K and R*y<1


def cap(l):
    # z=-x-17. B=2*l-5. The inner band has B>=5.
    return 17 + K*R**max(0,l-5)


def basin(n):
    """Return all (x,B,m) with -n<=x<0 reaching -260.
    Stop at a known distinct cycle (checked here), at nonnegative x,
    or at a previously decided smaller magnitude. A timeout is an error.
    """
    marked={-206,-17,-170,-2312}
    for s in marked:
        x=s
        for _ in range(100):
            assert x != -260
            x=(3*x+17)//2 if x%2 else x//2
            if x==s:
                break
        assert x==s
    memo=[None]
    for i in range(1,n+1):
        t=m=0
        u=i
        while u>=i and -u not in marked and u!=260:
            assert t<10000
            t+=1
            if u%2:
                u=(3*u-17)//2
                m+=1
            else:
                u//=2
        result=None
        if u==260:
            result=(2*t-3*m,m)
        elif 0<u<i and memo[u] is not None:
            b,m0=memo[u]
            result=(2*t-3*m+b,m+m0)
        memo.append(result)
        if result is not None:
            yield (-i,*result)


def first():
    n=ceil(cap(CUT-1))
    print("  terminal scan",n)
    band=[]
    low=[]
    ends=[]
    for x,b,m in basin(n):
        if 2*(-x-17)>=K-17 and -x-17<=K:
            band.append(b)
        if b<=5:
            low.append((x,b,m))
        if m%4==3 and b<=2*(CUT-1)-5:
            l=(b+5)//2
            if (x+pow(2,l,3)*U-17*pow(2,-1,3))%3==0:
                ends.append((l,x))
    assert min(band)==5 and min(b for x,b,m in low)==-7
    assert all(l>=2 for l,x in ends)
    print("  band minimum",min(band),"basin minimum",min(b for x,b,m in low))
    print("  terminal counts",dict(sorted(Counter(l for l,x in ends).items())))
    return low,ends


def cheap(e,a):
    return F(2)**e<F(3)**a


def integral_nodes(low):
    # k=r-2*s<=0. The node meeting b is x/17 with x integral.
    assert F(8,9)**100 < F(2)**(-11)
    for s in (0,1):
        for r in range(2*s+1):
            for x,b,m in low:
                if s and (x+17)%3**(2-r):
                    continue
                n=(x+17)//3**(2-r) if s else x
                for a in (range(-99,2) if r==0 else [r+1]):
                    if (a+6-m-2*s)%4:
                        continue
                    e=(3*a+b+2-6*s)//2
                    assert 2*e-3*a==b+2-6*s
                    if cheap(e,a) or (e,a)==(0,0):
                        yield s,r,n,e,a


def second(s,r,n,e,a):
    """Check whether the other helper arm can meet 9b-1.
    Return the exact invariant or a certificate of a different cycle.
    """
    z=n if s else 9*n-17*3**r
    def orbit(x,l):
        t=m=0
        seen=set()
        while (x,l) not in seen:
            if l==0 and x==1:
                return 2*t-7*m
            seen.add((x,l))
            if x%2:
                x=(3*x+17*3**l)//2
                m+=1
            else:
                x//=2
            while l and x%3==0:
                x//=3
                l-=1
            t+=1
            assert t<10000
        return None
    assert orbit(-1295,0)==-81
    actual=orbit(z,r)
    required=-81+2*e-7*(a+2*s)
    return actual,required


def small(low,ends):
    hits=[]
    identities=[]
    for s,r,n,e,a in integral_nodes(low):
        if a<=0:
            assert r==0
            if (n+pow(2,e,9)*3**(-a)*159-17)%9:
                continue
        elif (n+pow(2,e,MOD)*U-17*3**r)%3**min(a+1,H+1):
            continue
        if e==a==0:
            identities.append((s,n))
            continue
        hits.append((s,r,n,e,a))
    assert identities==[(0,-142)]
    for s in (0,1):
        for k in range(1,H+1):
            r=k+2*s
            a=r+1
            top=(3**a).bit_length()-1
            assert top-k<CUT
            for l,x in ends:
                for E,W in words(k,top-k-l):
                    t=k+E
                    e=t+l
                    n=(2**t)*x-17*W+s*17*3**k
                    if (n+2**e*U-17*3**r)%3**min(a+1,H+1)==0:
                        hits.append((s,r,n,e,a))
    for hit in hits:
        actual,required=second(*hit)
        print("  candidate",hit, "other invariant",actual,"required",required)
        assert actual!=required
        s,r,n,e,a=hit
        assert (n-17*3**r*18)%64 != 0
    assert len(hits)==6
    return hits


def check_centres():
    """Check the two numerator traces and the ternary change of variable."""
    def follow(x,steps):
        m=0
        path=[]
        for _ in range(steps):
            path.append(x)
            m+=x%2
            x=(3*x+17)//2 if x%2 else x//2
        return x,m,path
    for a,t,m,z,p,r in [(-142,8,6,-260,6,4),(-1295,54,27,1,7,2)]:
        assert follow(a,t)[:2]==(z,m)
        y,u,trace=follow(z,p)
        assert (y,u)==(z,r) and len(set(trace))==p
    assert 3061%9==1 and (17*3061+142-3*U)%6561==0
    assert (17*18+142)%64==0
    print("  verified both centre paths and windings, and the subball")


def run():
    check_centres()
    print("Centre -142/17, (17*v+142)/3 = 2084 mod 2187")
    low,ends=first()
    small(low,ends)
    hist=defaultdict(Counter)
    for l,x in ends:
        hist[l][(x+2**l*U)%MOD]+=1
    # Bound includes all l>=0 for convenience.
    series=F(17)/(1-y)+K*(sum(y**i for i in range(5))+y**5/(1-R*y))
    bulk=count(H+1,17,[1,3],H,hist,CUT,cap,series)
    show("  total conditional mass",bulk)
    assert bulk<F(534,1000)
    return bulk

if __name__=='__main__':
    run()
