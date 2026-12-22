"""Second checks for the certificates and combinatorics. No third-party packages."""

from fractions import Fraction as F
from math import comb, gcd
from pathlib import Path
import re
import centre
import counts
import line


HERE=Path(__file__).resolve().parent


def T(n):
    return (3*n+1)//2 if n%2 else n//2


def forms(b,s,j):
    """Follow the base and the base plus one increment as separate integers."""
    a,b=b,b+s
    for _ in range(j):
        assert a%2 == b%2
        a,b=T(a),T(b)
    return a,b


def rows():
    data=[list(map(int,l.split())) for l in (HERE/'links.tsv').read_text().splitlines()[1:]]
    text=(HERE/'Tables.lean').read_text()
    matches=re.findall(r'⟨⟨(\d+),(\d+)⟩,⟨(\d+),(\d+)⟩,(true|false),(\d+),(\d+),(\d+),(\d+)⟩',text)
    assert [[int(v=='true') if v in ('true','false') else int(v) for v in r] for r in matches]==data
    assert len(data)==352
    for u,(a,b,c,d,s,i,j,k,l) in enumerate(data):
        assert a>c>=0 and b>d>0 and 0<=a<b and b//(b&-b) in (1,81)
        for x,y,*_ in data[:u]:
            assert (a-x)%gcd(b,y)
        def edges(n,h):
            B=7570+294912*n
            return ((B,294912*h),(9*B-1,2654208*h))
        first,second=edges(a,b),edges(c,d)
        assert forms(*first[0],15+i)==forms(*second[s],15+j)
        assert forms(*first[1],15+k)==forms(*second[1-s],15+l)
    print("Physical row replay",len(data),"disjoint index progressions,",
          sum(r[4] for r in data),"crossed")
    counts.show("  union density",sum(F(1,v[1]) for v in data))


def suffix(h,q):
    # Independent recursion by prepending an odd step and a gap, starting
    # at the oldest step. For h odds the last offset is
    #   (q + 3*2^(-gap) * (previous offset))/2.
    # This gives a triangular update, with no cumulative gap sums.
    # Test the entire distribution through the largest used cost.
    D=(3**(counts.STOP+3)).bit_length()+8-counts.STOP
    ref=counts.suffixes(h,q,D)
    old=[{q*pow(2,-1,3)%3:1}]+[{} for _ in range(D)]
    for j in range(2,h+1):
        M=3**j
        inv=pow(2,-1,M)
        p=q*inv%M
        prev={}
        for d in range(D+1):
            # Increase the last gap by one or start it at zero.
            fresh={((x-p)*inv+p)%M:n for x,n in prev.items()}
            for x,n in old[d].items():
                key=(q+3*x)*inv%M
                fresh[key]=fresh.get(key,0)+n
            old[d]=prev=fresh
    assert old==ref
    print("Independent suffix recurrence agrees for h =",h,"through",D,"evens")


def weights(h,A,loss,extra):
    # Separate cumulative binomial evaluation, including endpoint cases.
    den,z,w=counts.weights(h,A,loss,extra=extra)
    for p in [0,1,3,4,5,12,27,93,218,len(z)-2,len(z)-1]:
        zz=ww=0
        for k in range(h,counts.STOP+1):
            for a in A:
                r=(2**extra*3**(k+a)).bit_length()-1-k-p
                if r>=0:
                    t=den//3**(k+a-loss)
                    zz+=t*comb(k-h+1+r,r)
                    ww+=t*comb(k+r,r)
        assert (zz,ww)==(z[p],w[p])
    assert 0<counts.ratio<1


def terminals():
    # Direct forward pass for every terminal of cost through 16.
    check=set()
    for x in range(-2**16,0):
        seen=set()
        u=x
        d=0
        while u not in seen and u!=-1 and d<=16:
            seen.add(u)
            d+=1-u%2
            u=T(u)
        if u==-1 and d<=16:
            check.add((x,d))
    assert check==set(line.terminals(18))
    for x,d in line.terminals(29):
        u=x
        t=e=0
        while u!=-1:
            assert t<300
            t+=1
            e+=1-u%2
            u=T(u)
        assert d==e
    print("Normalized terminals checked forward, exhaustive through d = 16")


def basin():
    # Independent reverse graph on the range of the forward scan. A path
    # that temporarily exits is not discarded. Instead compute the first
    # return to the range or certify a disjoint cycle by a repeated value.
    from array import array
    n=centre.ceil(centre.cap(centre.CUT-1))
    memo=array('i',[0])*(n+1)
    memo[260]=1
    for i in range(1,n+1):
        if memo[i]:
            continue
        trail=[]
        seen=set()
        x=i
        while x>0 and x not in seen and (x>n or memo[x]==0):
            seen.add(x)
            trail.append(x)
            x=(3*x-17)//2 if x%2 else x//2
        out=memo[x] if 0<x<=n else -1
        out=out or -1
        for v in reversed(trail):
            if out>0:
                out+=10000+v%2
            if v<=n:
                memo[v]=out
    assert 0 not in memo[1:]
    num=0
    for x,b,m in centre.basin(n):
        assert memo[-x]==1+10000*((b+3*m)//2)+m
        num+=1
    assert sum(v>0 for v in memo)==num
    print("Independent signed-basin table",num,"hits among",n,"possible terminals")


def contact():
    # Positive-integer sample. A coalescence on the normalized line
    # through the available binary depth must be seen by the arithmetic
    # rule. Individual inputs are not the proof of the lower bound.
    seen=0
    for L in range(1,15):
        n0=-507*pow(19683,-1,2**L)%2**L
        for r in range(8):
            n=n0+2**L*r
            x=506+19683*n
            u=x
            for i in range(L+1):
                assert (u+1)*2**i==3**i*(x+1)
                u=T(u)
            if L>=11:
                for offset,lag,clock in [(86526,3359232,20)]:
                    z=506+19683*(offset+lag*n)
                    v=x
                    for _ in range(11):
                        v=T(v)
                    for _ in range(clock):
                        z=T(z)
                    assert v==z
                    seen+=1
    print("Smallest first-contact map",seen,"sample contacts")


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    rows()
    contact()
    terminals()
    basin()
    for h,q,A,loss,extra in [(8,1,[1,2],0,8),(7,17,[1,3],6,0)]:
        suffix(h,q)
        weights(h,A,loss,extra)
    print("All secondary checks passed")
