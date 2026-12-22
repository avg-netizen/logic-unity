"""Exact search for a single affine helper on a full dyadic neighbourhood.
There is no pool cutoff on the helper's constant term.
"""
from fractions import Fraction as F
from collections import Counter
import line

LIMIT=84934656


def T(x):
    return (3*x+1)//2 if x%2 else x//2


def target5(x):
    t=m=0
    seen=set()
    while x not in seen:
        if x==-5:
            return 2*t-3*m
        seen.add(x)
        m+=x%2
        x=T(x)
        t+=1
        assert t<10000
    return None


def solve():
    # lambda=2^(d-s)*(3/2)^(-a), s in {0,1}.
    assert 2**27>LIMIT and F(3,2)**48>2*LIMIT
    Z=list(line.terminals(29))
    results=[]
    counts=Counter()
    for s in (0,1):
        for z,d in Z:
            if s==1 and (z+2)%3:
                continue
            n=(z+2)//3 if s else z
            if 2**d>2**s*LIMIT:
                continue
            for u in range(48):
                a=-u
                e=d-s-u
                if 2**d * 3**u > LIMIT * 2**(u+s):
                    break
                if (n+507*pow(2,e,19683)*3**u-506)%19683:
                    continue
                if n==-1 and a==e==0:
                    continue
                lam=F(2)**e*3**u
                other=n if s else 3*n-2
                b=target5(other)
                both=b==2*e-3*(a+s)
                counts[s,both]+=1
                results.append((lam,n,e,a,s,both))
    print("Uniform affine search, terminal integers",len(Z))
    print("  first hits by (crossed, both)",dict(counts))
    print("  minimum first hit",min(results))
    winners=sorted(x for x in results if x[-1])
    print("  simultaneous",winners)
    assert min(results)==(3359232,-38860,9,-8,0,False)
    assert winners==[(LIMIT,-662398,20,-4,0,True)]
    for n,target,i in [(-662398,-1,12),(-1987196,-5,136),(-38860,-1,11)]:
        e=9 if n==-38860 else 20
        x=n
        t=target
        for _ in range(e):
            x=T(x)
        j=0
        while x!=t:
            x=T(x)
            t=T(t)
            j+=1
            assert j<=i
        assert i==j
        print("  first aligned hit",n,(j,j+e),x)

    return sorted(results)

PAIR=18874368


def final_cells():
    """Uniform helper arm ending at 3x-2, with dilation at most PAIR.
    Compress -a>=8 to 8 or 9 by parity. This preserves both tags,
    admissibility on the progression, and can only lower dilation.
    """
    K=1000
    band=[(w,target5(-w-1)) for w in range(K+1)]
    assert min(b for w,b in band if b is not None)==0
    assert min(b for w,b in band if b is not None and 2*w>=K-1)==14
    assert 9*(K-1)>=8*K
    for p in range((PAIR**2).bit_length()):
        for u in range(10):
            a=-u
            if (p+3*a)%2:
                continue
            e=(p+3*a)//2
            lam=F(2)**e*3**u
            if lam>PAIR:
                continue
            residue=(506-507*pow(2,e,19683)*3**u)%19683
            for s in (0,1):
                B=p-3+3*s
                if B<0:
                    continue
                cap=1+K*F(2*K,K-1)**max(0,(B-14+1)//2)
                for n in range(residue-19683,-int(cap)//3**s-1,-19683):
                    if n==-1 and a==e==0:
                        continue
                    z=3*n-2 if s else n
                    if target5(z)!=B:
                        continue
                    other=target5(n if s else 3*n-2)
                    if other is None:
                        continue
                    tag=other-p-3*(1-s)
                    yield (lam,n,e,a,s,tag)


def two(first):
    # From the exact first list, a first helper meeting the left arm
    # can end at -5 with one of five possible tags. The other two
    # first hits are loops at (-1,0).
    tags={-9-u:F(3359232)*F(3,2)**u for u in range(5)}
    cheap=[entry for entry in first if entry[0]<=PAIR]
    expected=[(lam,-38860,9-u,-8-u,0,False) for u,lam in enumerate(tags.values())]
    expected.extend((F(2)**24,-197020,24,0,s,False) for s in (0,1))
    assert cheap==sorted(expected)
    assert target5(-116582)==36
    terminals=set(line.terminals(29))
    assert (-197020,24) in terminals and (-591062,25) in terminals
    pairs=[]
    Z=list(final_cells())
    for lam,n,e,a,s,tag in Z:
        if tag in tags:
            pairs.append((max(tags[tag],lam),n,e,a,s,tag))
    print("Uniform two-helper search, candidate final edges",len(Z))
    print("  minimum",min(pairs))
    assert min(pairs)[0] == PAIR
    print("  winners", [entry for entry in pairs if entry[0]==PAIR])



def next_meeting(n,e):
    """Earliest aligned link after the unique optimal first helper."""
    z=-116582
    d=max(-9,-e)
    for _ in range(9+d):
        z=T(z)
    for _ in range(e+d):
        n=T(n)
    while z!=n:
        z,n=T(z),T(n)
        d+=1
        assert d<500
    return d


def depths():
    limit=3359232
    cand=[]
    for p in range((limit**2).bit_length()):
        # A contact with precision <=70 requires e>=-70.
        for u in range((p+140)//3+1):
            if p%2!=u%2 or 2**p*9**u>limit**2*8**u:
                continue
            e=(p-3*u)//2
            assert e>=-70
            res=(506-507*pow(2,e,19683)*3**u)%19683
            for s in (0,1):
                B=p-9+3*s
                if B<0:
                    continue
                cap=1+1000*F(2000,999)**max(0,(B-14+1)//2)
                for n in range(res-19683,-int(cap)//3**s-1,-19683):
                    if (n,e,u)==(-38860,9,8):
                        continue
                    node=3*n-2 if s else n
                    if target5(node)==B:
                        cand.append((next_meeting(node,e),n,e,-u,s))
    early=sorted(x for x in cand if x[0]<70)
    print("Optimal growth, possible second contacts",len(cand))
    print("  all contacts at precision below 70",early)
    assert early==[(68,-19177,-19,-25,1)]
    assert min(d for d,n,e,a,s in cand if e>=0)==70

if __name__=='__main__':
    two(solve())
    depths()
