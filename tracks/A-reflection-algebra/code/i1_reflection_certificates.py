"""Reflection certificates for the raw calculus: executable check (2026-12-14, A-R988).

A certificate of a pattern with N rows is a strictly increasing assignment of points
theta_0 < ... < theta_(N+1) such that every row (s, l) is a *fact* at the points of s.
The only property of facts used is reflection: for a fact at x_0 < ... < x_k with step l
and a finite set F of points below x_k there is an order-preserving h on F, the identity
below x_0, with h(x_(i+l)) = x_i and all values below x_(k-l), that sends facts to facts.

This script checks symbolically, on every valid pattern with a given number of rows above
the base, that

  copy   if q = copied(p) is defined, then with theta' = h(theta) on the old names and the
         old points of names p..e (p, e the two cut columns of the last row) on the new
         names, every old row of q is the h-image of a fact and every copied row is
         *literally an old fact*; the top point drops from theta_(N+1) to theta_e;
  E      for a limit or successor last row, E(p, m) is the result of 2^m - 1 single copies
         with a pointer row whose three points are the same three old points each time;
  comp   counts how often M differs from copied (completion inserts rows), by class.

    python3 i1_reflection_certificates.py ROWS
"""
import sys, collections
from blp import *
from i1_small_census import patterns

def copy_points(p):
    """Symbolic points of copied(p): ('o', x) an old point, ('h', x) a reflected one."""
    rows, steps = p
    t, l = rows[-1], steps[-1]
    N = len(rows)                      # last row is row N: own N, next N + 1
    a, e = t[-l - 2], t[-l - 1]
    def h(x):                          # h(theta_x), x <= N
        if x < t[0]: return ('o', x)
        if x in t and t.index(x) - l >= 0: return ('o', t[t.index(x) - l])
        return ('h', x)
    th = {x: h(x) for x in range(N + 1)}
    for i in range(e - a + 1): th[N + i] = ('o', a + i)
    return th, a, e

def check_copy(p):
    q = copied(p)
    if q is None: return None
    rows, steps = p
    N = len(rows); t, l = rows[-1], steps[-1]
    th, a, e = copy_points(p)
    assert th[N] == ('o', a), (show(p), th)
    assert len(q[0]) == N - 1 + e - a
    # order: reflected points keep their order, lie below theta_e, and theta'_N = theta_a
    for i in range(N - 1):             # old rows: h-image of the same row
        assert q[0][i] == rows[i]
    for i in range(e - a):             # copied rows: the old fact of row a + i
        new, old = q[0][N - 1 + i], rows[a + i - 1]
        assert tuple(th[x] for x in new) == tuple(('o', x) for x in old), (show(p), new, old)
        assert q[1][N - 1 + i] == steps[a + i - 1]
    return e

def check_E(p, mmax=3):
    rows, steps = p
    t = rows[-1]; a = t[-3]; N = len(rows)
    blk = N - a
    q = delete(p); out = {}
    start = a
    for j in range(1, 2 ** mmax):
        n1 = length(q)
        r = (q[0] + ((start, n1 + 1, n1 + 2),), q[1] + (1,))
        q2 = copied(r)
        assert q2 is not None
        # the last block of q2 is the old block again: its start and the top keep their points
        start += blk
        q = q2
        assert length(q) == N - 1 + j * blk
        for m in range(1, mmax + 1):
            if j == 2 ** m - 1: out[m] = q
    for m in range(1, mmax + 1):
        assert out[m] == E(p, m), show(p)
    return True

if __name__ == '__main__':
    k = int(sys.argv[1])
    tot = collections.Counter()
    for p in patterns(k):
        c = case(p); tot['patterns'] += 1; tot['case ' + c] += 1
        if copied(p) is not None:
            check_copy(p); tot['copy checked'] += 1
        if c == 'limit':
            check_E(p); tot['E checked'] += 1
        if c == 'M':
            tot['M'] += 1
            if M(p) != copied(p): tot['M with completion'] += 1
    for key in sorted(tot): print('%-22s %d' % (key, tot[key]))
