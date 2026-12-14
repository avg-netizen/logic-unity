#!/usr/bin/env python3
"""Executable audit of the I-1 spacer transport note.

The functions ap_entry/copy/complete/materialize mirror the literal RawBLP
definitions, using one-based row ownership. This is not a Lean check.
Run with Python 3; no external dependencies.
"""
from itertools import combinations
from random import Random

BASE = (((0, 1, 2), 1), ((0, 1, 2, 3), 1))


def root(i):
    return (0, i, i + 1), 1


def ap_entry(t, l, x):
    a, b, n = t[-l-2], t[-l-1], t[-2]
    if x > b:
        return None
    if x < t[0]:
        return x
    if x < a:
        return t[t.index(x)+l] if x in t else None
    return n + x - a


def copy(p):
    if len(p) == 2:
        return None
    t, l = p[-1]
    if len(t) < l + 2 or t[-l-2] == 0:
        return None
    out = list(p[:-1])
    for s, k in p[t[-l-2]-1:t[-l-1]-1]:
        moved = tuple(ap_entry(t, l, x) for x in s)
        if None in moved:
            return None
        out.append((moved, k))
    return tuple(out)


def classify(p):
    if len(p) == 2:
        return "zero"
    if copy(p) is None:
        return "del"
    t, l = p[-1]
    if t[:3] == (0, 1, 2):
        if len(t) == 6 and l == 3:
            return "E"
        if len(t) == 5:
            return "successor"
    return "M"


def suitable(r):
    return len(r[0]) > 3 and len(r[0]) % 2 == 1


def plan(p, i):
    s, l = p[i-1]
    lo, x = s[l-1:l+1]
    interior = []
    first = True
    while x > lo:
        if not first:
            interior.append(x)
        first = False
        y = p[x-1][0][-3]
        assert y < x
        x = y
    return tuple(interior)


def complete(p, i, interior):
    xs = tuple(sorted(interior))
    u = len(xs)
    if not u:
        return p
    s, l = p[i-1]
    faces = tuple((s[:l] + xs[:r+1] + s[l:-1]
                   + tuple(range(i+1, i+r+2)), l+r+1) for r in range(u))
    last = (s[:l] + xs + s[l:-1] + tuple(range(i+1, i+u+2)), l+u)
    tail = tuple((tuple(x+u if x > i else x for x in s), l) for s, l in p[i:])
    return p[:i-1] + faces + (last,) + tail


def materialize(p):
    q = copy(p)
    assert q is not None
    for i in reversed([i for i, r in enumerate(q, 1) if suitable(r)]):
        q = complete(q, i, plan(q, i))
    return q


def expand(p, m):
    a = p[-1][0][-3]
    q = p[:-1]
    for _ in range(m):
        n = len(q) + 1
        q = copy(q + (((a, n, n+1), 1),))
        assert q is not None
    return q


def valid(p):
    if len(p) < 2 or p[:2] != BASE:
        return False
    for i, (r, l) in enumerate(p, 1):
        w = len(r)
        if w < 3 or any(x >= y for x, y in zip(r, r[1:])) or r[-2:] != (i, i+1):
            return False
        if w % 2:
            if l != (w-1)//2:
                return False
        elif w == 4:
            if l != 1:
                return False
        elif l not in (w//2, w//2-1):
            return False
    return True


def inflate(p, phi):
    """phi maps 0..length(p)+1; its last value is an end sentinel."""
    assert len(phi) == len(p)+2 and phi[:3] == (0, 1, 2)
    assert all(x < y for x, y in zip(phi, phi[1:]))
    out = [root(i) for i in range(1, phi[-1])]
    for i, (r, l) in enumerate(p, 1):
        j = phi[i]
        out[j-1] = tuple(phi[x] for x in r[:-2]) + (j, j+1), l
    return tuple(out)


def delete_trailing(p, phi):
    last = phi[-2]
    assert p[last:] == tuple(root(i) for i in range(last+1, len(p)+1))
    for k in range(len(p), last, -1):
        assert classify(p[:k]) == "del"
    return p[:last], phi[:-1] + (last+1,)


def copied_phi(p, phi):
    """Extend the map by copying the old gap pattern, not by translating it."""
    t, l = p[-1]
    a, b, n = t[-l-2], t[-l-1], t[-2]
    return phi[:n] + tuple(phi[n]+phi[x]-phi[a] for x in range(a, b+1))


def insert_phi(phi, i, k):
    j = phi[i]
    return phi[:i+1] + tuple(range(j+1, j+k+1)) + tuple(x+k for x in phi[i+1:])


def paired_materialize(p, phi):
    t, l = p[-1]
    a, b = t[-l-2], t[-l-1]
    assert t[0] > 0 or phi[b]-phi[a] == b-a
    P = inflate(p, phi)
    c, C = copy(p), copy(P)
    assert c is not None and C is not None
    f = copied_phi(p, phi)
    assert C == inflate(c, f) and valid(c) and valid(C)
    insertion_count = 0
    for i in reversed([i for i, r in enumerate(c, 1) if suitable(r)]):
        j = f[i]
        s, S = plan(c, i), plan(C, j)
        assert tuple(f[x] for x in s) == S
        c, C = complete(c, i, s), complete(C, j, S)
        f = insert_phi(f, i, len(s))
        insertion_count += len(s)
        assert C == inflate(c, f) and valid(c) and valid(C)
    assert c == materialize(p) and C == materialize(P)
    assert delete_trailing(C, f)[0] == inflate(c, delete_trailing(C, f)[1])
    return insertion_count


def paired_expand(p, phi, m):
    P = inflate(p, phi)
    a = p[-1][0][-3]
    assert a > 0
    q, Q, f = p[:-1], P[:-1], phi[:-1]
    assert Q == inflate(q, f)
    for _ in range(m):
        n, N = len(q)+1, len(Q)+1
        q1 = q + (((a, n, n+1), 1),)
        f1 = f + (N+1,)
        assert inflate(q1, f1) == Q + (((f[a], N, N+1), 1),)
        f, q, Q = copied_phi(q1, f1), copy(q1), copy(inflate(q1, f1))
        assert Q == inflate(q, f) and valid(q) and valid(Q)
    assert q == expand(p, m) and Q == expand(P, m)
    assert delete_trailing(Q, f)[0] == inflate(q, delete_trailing(Q, f)[1])


def unary_rank_trace(p, max_steps=50):
    """Exact rank on these controls: no limit cases occur on the trace."""
    rank = 0
    lengths = [len(p)]
    for _ in range(max_steps):
        assert valid(p)
        case = classify(p)
        if case == "zero":
            return rank, tuple(lengths)
        assert case in ("M", "del", "successor")
        rank += case == "successor"
        p = materialize(p) if case == "M" else p[:-1]
        lengths.append(len(p))
    raise AssertionError("expected a finite unary trace")


def test():
    rng = Random(169)
    pools = {}
    for n in range(3, 11):
        pool = []
        for w in range(3, min(n+2, 9)+1):
            steps = ((w-1)//2,) if w % 2 else (1,) if w == 4 else (w//2-1, w//2)
            pool.extend((xs+(n,n+1), l) for xs in combinations(range(n), w-2) for l in steps)
        pools[n] = tuple(pool)
    totals = dict(classification=0, M=0, M_crosses_spacers=0, nonempty_completions=0,
                  M_crosses_and_completes=0, E=0, E_crosses_spacers=0)
    max_width = 0
    for _ in range(23000):
        n = rng.randrange(3, 11)
        p = BASE + tuple(rng.choice(pools[i]) for i in range(3, n+1))
        t, l = p[-1]
        # Inject up to 3 spacers at each selected gap; no trailing spacers initially.
        f = [0,1,2]
        for i in range(3, n+1):
            f.append(f[-1]+1+rng.randrange(4))
        phi = tuple(f+[f[-1]+1])
        q = inflate(p, phi)
        assert valid(p) and valid(q)
        kind = classify(p)
        if kind == "M" and t[0] == 0:
            a,b = t[-l-2],t[-l-1]
            if phi[b]-phi[a] != b-a:
                continue
        assert classify(q) == kind
        totals["classification"] += 1
        if kind == "M":
            a,b = t[-l-2],t[-l-1]
            cross = phi[b]-phi[a] != b-a
            count = paired_materialize(p, phi)
            totals["M"] += 1
            totals["M_crosses_spacers"] += cross
            totals["nonempty_completions"] += count > 0
            totals["M_crosses_and_completes"] += cross and count > 0
            max_width = max(max_width, len(t))
        elif kind == "E":
            paired_expand(p, phi, rng.randrange(1,4))
            totals["E"] += 1
            a = t[-3]
            totals["E_crosses_spacers"] += phi[n]-phi[a] != n-a
    # The prior size-four materialization whose head is zero.
    p = BASE + (root(3), ((0, 3, 4, 5), 1))
    phi = (0, 1, 2, 3, 5, 6)
    q = inflate(p, phi)
    f = copied_phi(p, phi)
    assert classify(p) == classify(q) == "M"
    assert copy(q) != inflate(copy(p), f)
    assert copy(q)[-1] == ((3, 6, 7), 1)       # the copied spacer is active
    assert inflate(copy(p), f)[-1] == ((0, 6, 7), 1)
    assert all(totals[k] > 0 for k in totals)
    print(totals, "largest M row width", max_width)
    print("Negative control: head-zero materialization activates the copied spacer.")

    # A different head-zero control: spacer activation changes rank,
    # not merely the shape of a write. Both traces are entirely unary.
    p = BASE + (root(3), ((0,1,2,4,5),2), root(5), ((0,1,3,4,6,7),2))
    q = inflate(p, (0,1,2,3,5,6,7,8))
    rank0, path0 = unary_rank_trace(p)
    rank1, path1 = unary_rank_trace(q)
    assert (rank0, path0) == (2, (6,6,8,7,6,5,4,3,2))
    assert (rank1, path1) == (4, (7,8,12,15,14,13,12,11,10,9,8,7,10,9,8,7,6,5,4,3,2))
    print("Second negative control: ranks", rank0, "and", rank1, "on unary traces.")

if __name__ == "__main__":
    test()
