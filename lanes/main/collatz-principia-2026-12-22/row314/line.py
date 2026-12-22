"""Upper bound for contacts from x to a smaller comparison on the 506 line."""
from collections import Counter, defaultdict
from counts import F, count, show, words, y

H = 8
M = 3**H
CUT = 18


def terminals(cut=CUT):
    # Invert in w = -z-1. Inverse even is 2w+1. Inverse odd
    # is 2w/3 if 3 divides w, a strict decrease except at zero.
    ws = {0}
    for d in range(cut-1):
        for w in sorted(ws):
            assert w < 2**d
            yield -w-1, d
        nxt = set()
        for w in ws:
            u = 2*w+1
            while True:
                nxt.add(u)
                if u%3:
                    break
                u = 2*u//3
        ws = nxt


def bound(extra):
    print("Normalized comparison, x = 506 + 19683 n. Factor", 2**extra)
    Z = list(terminals())
    hist = defaultdict(Counter)
    for z,d in Z:
        hist[d+1][(z+169*2**(d+1))%M]+=1
    # Nonpositive a. lambda=2**(d-s)*(3/2)**(-a), d>=0.
    # d<=extra+1 and -a<17. The unchanged caller is not a new helper.
    assert 0<=extra<=8 and F(3,2)**17>2**9
    other=[]
    for s in (0,1):
        for z,d in Z:
            if s and (z+2)%3:
                continue
            n=(z+2)//3 if s else z
            for a in range(-16,1):
                e=a+d-s
                if F(2)**e/F(3)**a > 2**extra:
                    continue
                if (n+507*pow(2,e,19683)*3**(-a)-506)%19683==0:
                    other.append((s,n,e,a))
    assert other==[(0,-1,0,0)]
    hits = Counter()
    for s in (0,1):
        for k in range(-s, H):
            r, a = k+s, k+s+1
            top = extra+(3**a).bit_length()-1
            assert top-k < CUT
            for z,d in Z:
                limit = top-k-d-1
                if limit<0:
                    continue
                for E,R in (words(k,limit) if k>0 else [(0,0)]):
                    e = k+1+E+d
                    if k<0:
                        if (z+2)%3:
                            continue
                        N = (z+2)//3
                    else:
                        N = 2**(k+E)*z - R + 2*s*3**k
                    if (N+169*2**e-506*3**r)%M==0:
                        hits[s,k]+=1
    print("  small hits by (orientation,k)",dict(hits))
    small=sum(F(n,3**(k+s+1)) for (s,k),n in hits.items())
    show("  k < 8",small)
    # At ell=d+1 there are at most 2^d possible negative terminals.
    bulk=count(H,1,[1,2],0,hist,CUT,lambda l:2**(l-1),y/(1-2*y),extra=extra)
    show("  total conditional mass",small+bulk)
    assert small+bulk < {0:F(2322,1000000), 7:F(441146,1000000), 8:F(901137,1000000)}[extra]
    return small+bulk

if __name__=='__main__':
    for extra in (0,7,8):
        bound(extra)
