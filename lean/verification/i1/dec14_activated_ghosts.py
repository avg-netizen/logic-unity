#!/usr/bin/env python3
"""Replays the actual M/M/M→del activated spacer obstruction.

Uses the source-faithful RawBLP mirror from the spacer transport audit,
not an assumed pure pointer rewriting rule.
"""
from dec14_spacer_transport import (
    BASE, Random, combinations, ap_entry, classify, complete, copied_phi, copy, expand, inflate,
    insert_phi, materialize, plan, root, suitable, unary_rank_trace, valid,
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


def left_dominated(native, padded, f):
    """A retained extra head is bounded by the actual immediately preceding image row's head."""
    ghosts = check_matched(native, padded, f)
    for j,y in ghosts.items():
        owner = max(i for i in f[1:-1] if i < j)
        if y > padded[owner-1][0][0]:
            return False
    return True


def has_left_read(native, padded, f):
    ghosts = check_matched(native,padded,f)
    for j,y in ghosts.items():
        owner = max(i for i in f[1:-1] if i < j)
        if y not in padded[owner-1][0][:-1]:
            return False
    return True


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
    assert check_matched(p,P,f) == {4:0} and left_dominated(p,P,f)
    q,Q,g = transport_m(p,P,f)
    assert all(not suitable(row) or plan(w,i)==() for w in (q,Q) for i,row in enumerate(w,1))
    assert check_matched(q,Q,g) == {4:0,13:7} and left_dominated(q,Q,g)
    r,R,h = transport_m(q,Q,g)
    assert check_matched(r,R,h) == {4:0,13:7} and left_dominated(r,R,h)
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
    print("Left-neighbor dominance survives both writes (blocking 7 is below preceding head 9).")

    # This triangle is not asserted to have arisen from an initially
    # zero spacer. In fact it violates left-neighbor dominance.
    p = BASE + tuple(((0,1,2,j,j+1),2) for j in range(3,8)) + (((3,5,8,9),1),)
    f = tuple(x + (x >= 6) for x in range(len(p)+2))
    padded = inflate(p,f)
    forged = padded[:5] + (((4,6,7),1),) + padded[6:]
    assert check_matched(p,forged,f) == {6:4}
    assert not left_dominated(p,forged,f)
    assert classify(p) == "M" and classify(forged) == "del"
    assert unary_rank_trace(p) == (8,(8,10,9,8,7,6,5,4,3,2))
    assert unary_rank_trace(forged) == (7,(9,8,7,6,7,6,5,4,3,2))
    print("Arbitrary-extra control: ranks 8 and 7, outside the propagated spacing invariant.")

    # Inequality alone does not give rank reflection either.
    r = BASE + tuple(((5,j,j+1),1) if j==6 else ((0,1,2,j,j+1),2)
                     for j in range(3,9)) + (((3,5,9,10),1),)
    g = tuple(x+(x>=7) for x in range(len(r)+2))
    spaced = inflate(r,g)
    extra = spaced[:6] + (((4,7,8),1),) + spaced[7:]
    assert left_dominated(r,extra,g)
    assert not has_left_read(r,extra,g)
    assert classify(r) == "M" and classify(extra) == "del"
    assert unary_rank_trace(r)[0] == 10 and unary_rank_trace(extra)[0] == 9
    print("Dominated but unshared extra: literal ranks 10 and 9.")

def transport_e(p,P,f,m):
    a = p[-1][0][-3]
    q,Q,g = p[:-1],P[:-1],f[:-1]
    assert has_left_read(q,Q,g)
    for _ in range(m):
        n,N = len(q)+1,len(Q)+1
        t,T = q+(((a,n,n+1),1),), Q+(((g[a],N,N+1),1),)
        g = copied_phi(t,g+(N+1,))
        q,Q = copy(t),copy(T)
        assert has_left_read(q,Q,g)
    assert q==expand(p,m) and Q==expand(P,m)
    return q,Q,g


def test_left_read_rank_reflection():
    rng = Random(4310)
    pools = {}
    for n in range(3,10):
        pool = []
        for w in range(3,min(n+2,9)+1):
            steps = ((w-1)//2,) if w % 2 else (1,) if w==4 else (w//2,w//2-1)
            pool.extend((r+(n,n+1),l) for r in combinations(range(n),w-2) for l in steps)
        pools[n]=pool
    totals = dict(seeds=0,edges=0,zero_head_writes_across_ghosts=0,
                  positive_ghost_states=0,including_after_a_limit=0)
    for _ in range(3000):
        n=rng.randrange(4,10)
        p=BASE+tuple((((0,1,2,j,j+1),2) if rng.random()<.3 else rng.choice(pools[j]))
                     for j in range(3,n+1))
        if any(suitable(r) and plan(p,i) for i,r in enumerate(p,1)):
            continue
        f=[0,1,2]
        for i in range(3,n+1):
            f.append(f[-1]+1+(rng.randrange(3) if p[i-2][0][0]==0 else 0))
        f=tuple(f+[f[-1]+1])
        P=inflate(p,f)
        assert has_left_read(p,P,f)
        totals["seeds"] += 1
        for k in range(10):
            if len(p)>65 or len(P)>100:
                break
            assert has_left_read(p,P,f)
            if any(h>0 for h in check_matched(p,P,f).values()):
                totals["positive_ghost_states"] += 1
            c=classify(p)
            assert c==classify(P)
            if c=="zero":
                break
            totals["edges"] += 1
            if c=="M":
                t,l=p[-1]
                a,b=t[-l-2],t[-l-1]
                if t[0]==0 and f[b]-f[a]>b-a:
                    totals["zero_head_writes_across_ghosts"]+=1
                p,P,f=transport_m(p,P,f)
            elif c=="E":
                p,P,f=transport_e(p,P,f,rng.randrange(1,3))
                totals["including_after_a_limit"]+=1
            else:
                p,P,f=p[:-1],P[:-1],f[:-1]
            assert has_left_read(p,P,f)
            P,f=P[:f[-2]],f[:-1]+(f[-2]+1,)
    assert all(totals.values())
    print("Shared-left-read audit:", totals)


def test_exact_doubling():
    p = BASE+(root(3),((0,1,2,4,5),2),root(5),((0,1,3,4,6,7),2))
    checked = []
    for k in range(10):
        f = tuple(x + k*(x>=4) for x in range(len(p)+2))
        spaced = inflate(p,f)
        assert has_left_read(p,spaced,f)
        rank, lengths = unary_rank_trace(spaced,max_steps=20000)
        assert rank == 2**(k+1)
        checked.append(rank)
    print("Guarded k-spacer family, k=0..9, exact rank:", checked)


def test_universal_local_blocker():
    cases = 0
    max_width = 0
    for i in range(3,9):
        for w in range(3,min(i+2,8)+1):
            ell = (w-1)//2 if w%2 else (1 if w==4 else w//2)
            for body in combinations(range(i),w-2):
                left = body+(i,i+1),ell
                for h in range(1,i):
                    if h in body:
                        continue
                    A = tuple(sorted({0,*body}))
                    step = len(A)+2
                    n = i+step+1
                    r = A+(i,i+1)+tuple(range(n+2-step,n+2)),step
                    P = BASE+tuple(root(j) for j in range(3,i))+(left,)+tuple(
                        root(j) for j in range(i+1,n))+(r,)
                    f = tuple(j+(j>=i+1) for j in range(len(P)+2))
                    Q0 = inflate(P,f)
                    Q = Q0[:i]+(((h,i+1,i+2),1),)+Q0[i+1:]
                    assert check_matched(P,Q,f)=={i+1:h}
                    assert classify(P)=="M" and classify(Q)=="del"
                    t,l = Q[-1]
                    a,b = t[-l-2],t[-l-1]
                    assert (a,b)==(i,i+2)
                    assert [(j,x) for j in range(a,b) for x in Q[j-1][0]
                            if ap_entry(t,l,x) is None] == [(i+1,h)]
                    cases+=1
                    max_width=max(max_width,len(r[0]))
    assert cases > 0
    print("Unshared positive head exposed by an even M:",cases,
          "terminals; largest terminal width",max_width)


if __name__ == "__main__":
    test()
    test_left_read_rank_reflection()
    test_exact_doubling()
    test_universal_local_blocker()
