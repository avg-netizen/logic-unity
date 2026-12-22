"""Return the at most three indices whose failure parity determines a test.
This utility never tries to decide whether a general orbit reaches 1.
"""
from pathlib import Path
import argparse

ROWS = [tuple(map(int,l.split())) for l in
        (Path(__file__).with_name("links.tsv")).read_text().splitlines()[1:]]


def quick(n):
    x=506+19683*n
    y=3*x-2
    def T(u):
        return (3*u+1)//2 if u%2 else u//2
    for _ in range(24):
        x,y=T(x),T(y)
    return x==y


def lookup(n):
    for a,b,c,d,*_ in ROWS:
        if n>=a and (n-a)%b==0:
            return c+d*((n-a)//b)
    return None


def reduce_index(n):
    if n<0:
        raise ValueError("Use a nonnegative integer")
    while (k:=lookup(n)) is not None:
        assert 0<=k<n
        n=k
    if (507+19683*n)%2**68==0:
        x1=507+19683*n
        starts=[3359232*x1-38860,3**25*(x1//2**19)-19177,196608*x1-201868]
        assert all(x%19683==506 for x in starts)
        indices=[(x-506)//19683 for x in starts]
    else:
        indices=[n]
    assert all(0<=k<=86526+3359232*n and (507+19683*k)%2**68 and
               lookup(k) is None for k in indices)
    return [k for k in indices if not quick(k)]


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("indices",nargs="+",type=int)
    for n in parser.parse_args().indices:
        print(n,"->",reduce_index(n))
