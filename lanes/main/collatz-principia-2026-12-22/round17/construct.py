#!/usr/bin/env python3
"""Construct exact, uniformly paddable ternary window balances. No optimizer."""
from collections import Counter
from fractions import Fraction
from math import comb, factorial
import argparse
import json
from pathlib import Path

from width_five import graph_bound, require


def check_circulation(a, K):
    """Edges are k-trit words ordered from the units end."""
    require(len(a) == 3*K and sum(a) == 0, "wrong total on ordinary windows")
    excess = [0]*K
    for i, v in enumerate(a):
        excess[i % K] += v
        excess[i // 3] -= v
    require(not any(excess), "nonzero boundary on ordinary windows")


def lift(a, K, positive):
    """Lift a zero-total circulation on trit windows to the doubling machine.

    With N = 3K the two edges y and y+N receive the same coefficient t_y.
    The projected flow is 2*t[i]-t[2*i]-t[2*i+1] with cyclic indices.
    Take discrete primitives to solve along the orbits of i -> 2*i.
    """
    check_circulation(a, K)
    N = 3*K
    # The index map i -> 2*i has a tail when N is even. Every orbit
    # reaches a multiple of 2**b within b steps, then is periodic.
    h2 = N & -N
    n = N // h2
    period, residue = 1, 2 % n
    while residue != 1:
        period += 1
        residue = 2*residue % n
    D = h2*(2**period-1)
    sums = [0]
    for v in a:
        sums.append(sums[-1]+v)
    u = [None]*N
    for i in range(0,N,h2):
        if u[i] is not None:
            continue
        j, p, v = i, 0, 0
        while True:
            v = 2*v + sums[j]
            j = 2*j % N
            p += 1
            if j == i:
                break
        require(D % (2**p-1) == 0, "bad permutation period")
        v *= D // (2**p-1)
        for _ in range(p):
            u[j] = v
            v = 2*v-D*sums[j]
            j = 2*j % N
        require(v == u[i], "primitive failed to close")
    step = h2
    while step > 1:
        for i in range(step//2,N,step):
            u[i], rem = divmod(u[2*i % N]+D*sums[i],2)
            require(not rem, "nonintegral transient")
        step //= 2
    u.append(u[0])
    t = [u[i+1]-u[i] for i in range(N)]
    if positive:
        minimum = min(t)
        t = [x-minimum for x in t]
    h = t+t
    for i in range(N):
        require(2*t[i]-h[2*i]-h[2*i+1] == D*a[i], "wrong lift")
    for j in range(2*K):
        require(sum(h[j::2*K]) == sum(h[3*j:3*j+3]), "unbalanced lift")
    return D, h


def cycles(flow, V):
    """Decompose a nonnegative circulation into weighted directed cycles."""
    remaining = flow.copy()
    for seed in range(V):
        while any(remaining[seed::V]):
            path = []
            seen = {}
            j = seed
            while j not in seen:
                seen[j] = len(path)
                z = max(range(j, 3*V, V), key=remaining.__getitem__)
                require(remaining[z] > 0, "walk ran out of positive edges")
                path.append(z)
                j = z//3
            cycle = path[seen[j]:]
            weight = min(remaining[z] for z in cycle)
            for z in cycle:
                remaining[z] -= weight
            yield cycle, weight
    require(not any(remaining), "unused edges")


def connector(s, t, k, V):
    """A k-edge path from s to t, stored as edge numbers."""
    x = (t*3**k - s + V - 1)//V
    path = []
    for _ in range(k):
        x, d = divmod(x, 3)
        z = s + V*d
        path.append(z)
        s = z//3
    require(s == t and x == 0, "bad connector")
    return tuple(path)


def terminal(p, q, K):
    """The desired leading arc fixes the high carry and restricts the endpoint."""
    j = p if p >= 2*K//3 else max(3*p, 2*q)
    require(j//2 == q and (j if j < K else j//3) == p, "bad leading arc")
    return j


def statistics(blocks, e, K, r):
    """Return ordinary count changes and first moments measured from the top.

    Each block contains a sequence of edge numbers and a repetition count.
    A repeated block has to return to its entry state.
    """
    n = sum(len(edges)*reps for edges, reps in blocks)
    length = 2*r + n + e
    counts, moments = Counter(), Counter()
    V = 2*K
    N = 3*K
    j = e*(V-1)
    if e:
        counts[N-1] -= 1
        moments[N-1] += length-r
    pos = 0
    for edges, reps in blocks:
        initial = j
        for u, z in enumerate(edges):
            require(z % V == j, "incompatible carry states")
            j = z//3
            a, b = z % N, z//2
            cost = reps*(pos+u+r-length) + len(edges)*reps*(reps-1)//2
            counts[a] += reps
            counts[b] -= reps
            moments[a] += cost
            moments[b] -= cost + e*reps
        require(reps == 1 or j == initial, "repeated path is not a loop")
        pos += len(edges)*reps
    require(j//K == e and j//2 >= K//3, "ends have different lengths")
    if e:
        counts[j] += 1
        moments[j] += n+r-length
    return length, counts, moments


def aggregate(rows, K, r, mode):
    result = [0]*(3*K)
    lengths = []
    for e, blocks, mass in rows:
        length, cnt, rel = statistics(blocks, e, K, r)
        lengths.append(length)
        for i, value in (cnt if mode == "counts" else rel).items():
            result[i] += mass*value
    check_circulation(result, K)
    return result, lengths


def progression(count, step, d):
    """Sums of powers of 0, step, ..., (count-1)*step by telescoping."""
    sums = [count]
    for j in range(1, d+1):
        num = count**(j+1) - sum(comb(j+1, q)*sums[q] for q in range(j))
        value, rem = divmod(num, j+1)
        require(not rem, "power sum did not divide")
        sums.append(value)
    return [v*step**j*comb(d, j) for j, v in enumerate(sums)]


def power_delta(blocks, e, K, r, extra, d):
    """Ordinary part of M_d - L^d C after extra low padding."""
    length = 2*r + sum(len(edges)*reps for edges, reps in blocks) + e + extra
    common = length**d
    delta = Counter()
    pos = r+extra
    N = 3*K
    if e:
        delta[N-1] -= pos**d-common
    for edges, reps in blocks:
        coeff = progression(reps, len(edges), d)
        for i, z in enumerate(edges):
            first = pos+i
            left = right = 0
            for v in coeff:
                left = left*first + v
                right = right*(first+e) + v
            delta[z % N] += left-reps*common
            delta[z//2] -= right-reps*common
        pos += len(edges)*reps
    if e:
        delta[blocks[-1][0][-1]//3] += pos**d-common
    return delta, common


def next_degree(support, rows, K, r, d):
    """Keep moments below d fixed and kill degree d by finite differences."""
    V = 2*K
    residual = [0]*(3*K)
    vector = []
    for index, extra, weight in support:
        e, blocks, _ = rows[index]
        delta, common = power_delta(blocks, e, K, r, extra, d)
        for key, value in delta.items():
            residual[key] += weight*value
        vector.append(-weight*common)
    D, flow = lift([-x for x in residual], K, False)
    corrections = [-sum(flow[j::V]) for j in range(V)] + flow
    first = {}
    for i, (index, _, _) in enumerate(support):
        vector[i] *= D
        if index < 4*V:
            first.setdefault(index, i)
    for index, v in enumerate(corrections):
        vector[first[index]] += v
    # A common sufficiently large spacing makes every altered mass positive.
    bound = max((d+1)*comb(d, d//2)*abs(v)//(D*factorial(d)*w)
                for (_, _, w), v in zip(support, vector))
    spacing = 1 << ((bound.bit_length()+d-1)//d)
    basis = D*factorial(d)*spacing**d
    result = []
    for (index, shift, w), v in zip(support, vector):
        for j in range(d+1):
            mass = w*basis + (d+1)*(-1)**(d-j)*comb(d, j)*v
            require(mass > 0, "nonpositive finite-difference mass")
            result.append((index, shift+j*spacing, mass))
    return result


def construct(width, upper=True, degree=1):
    """Yield (weight, parity, padding, repeated blocks of low-first trits of X).
    The unpadded argument and image are 2*X+e and 3**e*X+2*e.
    """
    require(degree >= 0, 'negative degree')
    _, cyc, _ = graph_bound(width, upper)
    k = width
    r = k//2
    K = 3**(k-1)
    V = 2*K
    # Root the family at an even departure. All its paths will carry extra loops.
    offset = next(i for i, p in enumerate(cyc) if p >= 2*K//3)
    cyc = cyc[offset:]+cyc[:offset]
    base = []
    for p, q in zip(cyc, cyc[1:]+cyc[:1]):
        e = int(p < 2*K//3)
        base.append((e, connector(e*(V-1), terminal(p, q, K), k, V)))
    B = base[0][1]
    P = [connector(0, j, k, V) for j in range(V)]
    R = [connector(j, 0, k, V) for j in range(V)]
    # Reserve all vertex and edge loops to span the later position correction.
    rows = [[0, [(P[j]+R[j]+B, 1)], 1] for j in range(V)]
    rows += [[0, [(P[z % V]+(z,)+R[z//3]+B, 1)], 1] for z in range(3*V)]
    rows += [[e, [(path, 1)], 4*V] for e, path in base[1:]]
    cnt, _ = aggregate(rows, K, r, "counts")
    D, lifted = lift([-x for x in cnt], K, True)
    pieces, load = [], [0]*V
    for loop, amount in cycles(lifted, V):
        i = min(range(len(loop)), key=lambda a: load[loop[a] % V])
        vertex = loop[i] % V
        pieces.append((vertex, tuple(loop[i:]+loop[:i]), amount))
        load[vertex] += amount
    repetitions = 1+max(load)//D
    for row in rows:
        row[2] *= D*repetitions
    for v, loop, weight in pieces:
        rows[v][2] -= weight
        require(rows[v][2] > 0, "exhausted a connector row")
        rows.append([0, [(P[v], 1), (loop, repetitions), (R[v]+B, 1)], weight])
    cnt, _ = aggregate(rows, K, r, "counts")
    require(not any(cnt), "failed to balance counts")
    rel, lengths = aggregate(rows, K, r, "relative")
    D, g = lift([-x for x in rel], K, False)
    # Signed coefficients of the rooted edge loops, less their vertex loops.
    a = [-sum(g[j::V]) for j in range(V)] + g + [0]*(len(rows)-4*V)
    require(sum(a) == 0, "root mass changed")
    # A common total length can be increased without changing the first moments.
    common = max(L-v//(D*row[2]) for L,v,row in zip(lengths,a,rows))
    support = []
    for index, (L, v, row) in enumerate(zip(lengths, a, rows)):
        weight = D*row[2]
        shift, rest = divmod(v, weight)
        extra = common+shift-L
        require(extra >= 0, "negative shift")
        support.append((index, extra, weight-rest))
        if rest:
            support.append((index, extra+1, rest))
    for d in range(2, degree+1):
        support = next_degree(support, rows, K, r, d)
    for index, extra, mass in support:
        e, blocks, _ = rows[index]
        packed = tuple((''.join(str(z//V) for z in block), times)
                       for block, times in blocks)
        yield mass, e, k-1+extra, packed


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int)
    parser.add_argument("--degree", type=int, default=1)
    parser.add_argument("--lower", action="store_true")
    parser.add_argument("--emit", type=Path)
    args = parser.parse_args()
    rows = list(construct(args.width, not args.lower, args.degree))
    print("rows",len(rows),"max padding",max(v[2] for v in rows),"max weight bits",max(v[0].bit_length() for v in rows))
    total = sum(x[0] for x in rows)
    print("odd fraction",Fraction(sum(x[0] for x in rows if x[1]), total))
    if args.emit:
        with args.emit.open('w') as f:
            for weight, e, pad, blocks in rows:
                print(json.dumps([hex(weight),e,pad,blocks], separators=(',',':')),file=f)
