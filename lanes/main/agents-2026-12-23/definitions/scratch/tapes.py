#!/usr/bin/env python3
"""Validity, copying, completing, the rules and the calls, written from the text of section 1 of EXPOSITION.md (and nothing else).
A tape is a list of rows (entries, step); rows are numbered from 1."""

def row(P, i): return P[i-1]

def step_fits(n, s):
    if n % 2 == 1: return s == (n-1)//2          # length 2l+1 has step l
    if n == 4: return s == 1                     # length 4 has step 1
    return n > 4 and s in (n//2, n//2-1)         # an even length 2l > 4 has step l or l-1

def valid(P):
    if P[:2] != [((0,1,2),1), ((0,1,2,3),1)]: return False
    for i, (t, s) in enumerate(P, 1):
        if any(x >= y for x, y in zip(t, t[1:])): return False
        if len(t) < 3 or t[-2:] != (i, i+1): return False
        if not step_fits(len(t), s): return False
    return True

def copying(P):
    """None if the last row cannot be copied."""
    t, l = P[-1]
    a, b = t[-(l+2)], t[-(l+1)]
    if a == 0: return None
    d = t[-2]
    out = P[:-1]
    for i in range(a, b):                        # the rows a, a+1, ..., b-1
        r, s = row(P, i)
        new = []
        for x in r:
            if x >= a: new.append(x + (d-a))
            elif x < t[0]: new.append(x)
            elif x in t: new.append(t[t.index(x)+l])   # l places after x
            else: return None
        out.append((tuple(new), s))
    return out

def completing(P, i):
    t, l = row(P, i)
    assert len(t) == 2*l+1 and l > 1
    x, p = t[l], t[l-1]                          # the middle entry, and the entry before it
    met = []
    while True:
        x = row(P, x)[0][-3]                     # the third entry from the end of row x
        if x <= p: break
        met.append(x)
    T = tuple(sorted(met))
    u = len(T)
    if u == 0: return P
    A, M = t[:l], t[l:-2]
    assert len(M) == l-1
    new = [(A + T[:r] + M + tuple(range(i, i+r+1)), l+r) for r in range(1, u+1)]
    new.append((A + T + M + tuple(range(i, i+u+2)), l+u))
    up = [(tuple(x+u if x > i else x for x in r), s) for r, s in P[i:]]
    return P[:i-1] + new + up

def complete_all(P):
    for i in [i for i in range(len(P), 0, -1) if len(row(P, i)[0]) % 2 == 1 and len(row(P, i)[0]) > 3]:
        P = completing(P, i)
    return P

def rule(P):
    if len(P) == 2: return 1
    if copying(P) is None: return 2
    t, l = P[-1]
    if t[:3] == (0,1,2) and len(t) == 5: return 3
    if t[:3] == (0,1,2) and len(t) == 6 and l == 3: return 4
    return 5

def rounds(P, m):
    a = P[-1][0][3]
    Q = P[:-1]
    for _ in range(m):
        n = len(Q)
        Q = copying(Q + [((a, n+1, n+2), 1)])
        if Q is None: return None
    return Q

def call(P, i):
    k = rule(P)
    if k == 1: return None
    if k == 4: return rounds(P, i+1)
    if i > 0: return None
    if k in (2, 3): return P[:-1]
    return complete_all(copying(P))

def show(P): return "-" if P is None else ";".join(",".join(map(str, t)) + "/" + str(s) for t, s in P)
