#!/usr/bin/env python3
"""Replays the actual M/M/M→del activated spacer obstruction.

Uses the source-faithful RawBLP mirror from the spacer transport audit,
not an assumed pure pointer rewriting rule.
"""
from dec14_spacer_transport import (
    BASE, ap_entry, classify, complete, copied_phi, copy, inflate,
    insert_phi, materialize, plan, suitable, valid,
)


def check_matched(native, padded, f):
    assert valid(native) and valid(padded)
    assert len(f) == len(native)+2 and f[-1] == len(padded)+1
    assert f[:3] == (0, 1, 2) and all(x < y for x, y in zip(f, f[1:]))
    images = set(f[1:-1])
    ptrs = set(f[:-1])
    ghosts = {}
    for i, (s, l) in enumerate(native, 1):
        j = f[i]
        assert padded[j-1] == (tuple(f[x] for x in s[:-2]) + (j,j+1), l)
    for j, (s, l) in enumerate(padded, 1):
        if j not in images:
            assert len(s) == 3 and l == 1 and s[0] in ptrs
            ghosts[j] = s[0]
    return ghosts


def transport_m(native, padded, f):
    assert f[-2] == len(padded) and classify(native) == classify(padded) == "M"
    a, A = copy(native), copy(padded)
    g = copied_phi(native, f)
    check_matched(a, A, g)
    for i in reversed([i for i,r in enumerate(a,1) if suitable(r)]):
        j = g[i]
        s, S = plan(a,i), plan(A,j)
        assert tuple(g[x] for x in s) == S
        a, A, g = complete(a,i,s), complete(A,j,S), insert_phi(g,i,len(s))
        check_matched(a, A, g)
    assert a == materialize(native) and A == materialize(padded)
    return a, A, g


def test():
    p = BASE + (
        ((2,3,4),1),
        ((0,1,2,3,4,5),2),
        ((0,1,3,4,5,6),2),
        ((2,4,5,6,7),2),
        ((0,1,2,7,8),2),
        ((0,3,4,7,8,9),3),
        ((4,6,8,9,10),2),
        ((0,1,2,3,5,6,7,8,10,11),5),
    )
    f = (0,1,2,3,5,6,7,8,9,10,11,12)
    P = inflate(p,f)
    assert check_matched(p,P,f) == {4:0}
    q,Q,g = transport_m(p,P,f)
    assert all(not suitable(row) or plan(w,i)==() for w in (q,Q) for i,row in enumerate(w,1))
    assert check_matched(q,Q,g) == {4:0,13:7}
    r,R,h = transport_m(q,Q,g)
    assert check_matched(r,R,h) == {4:0,13:7}
    assert h[-2] == len(R)
    assert classify(r) == "M" and classify(R) == "del"

    t,l = R[-1]
    assert (t,l) == ((5,9,12,14,15,16,17),3)
    a,b = t[-l-2],t[-l-1]
    assert (a,b) == (12,14)
    blocked = [(j,x) for j in range(a,b) for x in R[j-1][0]
               if ap_entry(t,l,x) is None]
    assert blocked == [(13,7)]
    print("Literal replay (native/padded length and case):")
    for x,y in ((p,P),(q,Q),(r,R)):
        print(len(x), len(y), classify(x), classify(y))
    print("Blocking donor/entry: padded owner 13, name 7 in [5,12) unpinned.")

if __name__ == "__main__":
    test()
