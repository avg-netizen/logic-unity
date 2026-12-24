#!/usr/bin/env python3
"""attack.py: second reading of unique-reading/PROOF.md: U.2, U.5, U.6, U.7 and Theorem A on tapes built to attack them.
Definitions: finite-paper/scratch/text.py (written from the text of finite-paper/PROOF.md, not the program used by the author of the proof). The reader below lists ALL readings and uses no lemma of the proof.
Sources: long words, kids with equal rows, kids whose tapes are beginnings of each other, raises before seeds and before moves, moves nested in all three places."""
import sys, random, time, collections
SEED, LIM, SECS = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
sys.argv = ['x', 'none']; sys.path.insert(0, '/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/finite-paper/scratch')
from text import *
rnd = random.Random(SEED); C = collections.Counter()
fe = lambda r: r[0][0]
e4 = lambda r: r[0][3] if len(r[0]) > 3 else 0
closed = lambda X: not X or fe(X[0]) == 3
def H(l, P, j): t = T(l, j); return t + Bl(P, j, j + len(t))
def Lof(l, P, Q): o = slot(P + Lr(l, P, Q, slot(P))); return o, Lr(l, P, Q, o)

# --- all readings of a tape at exactly level l or above: (level, |P|, |Q|, events), events = ('k', rows) or ('l', place)
@memo
def tape(k, U):
    """is U = R_k(p) for a legal p?  By exhaustive search, for every cut."""
    if U == F: return True
    if U[:5] != F: return False
    l = k
    while len(T(l, 9)) <= len(U):
        if any(True for _ in moves(l, U)): return True
        l += 1
    return False
def moves(l, U):
    for i in range(5, len(U)):
        P = U[:i]; h = H(l, P, slot(P))
        if U[i:i + len(h)] != h or not tape(l, P): continue
        Z = U[i + len(h):]; j1 = slot(P) + len(T(l, 9)); de = j1 - 4 + 4 + len(P)
        for n in range(5, len(Z) + 1):
            Q = unr(de, Z[:n])
            if rel(j1 - 3, de, Q) != Z[:n] or not tape(l, Q): continue
            o, L = Lof(l, P, Q)
            for ev, rest in stream_all(l, o, L, (), Z[n:]):
                if not rest: yield (l, i, n, ev)
def stream_all(l, o, L, xs, V):
    """every way to read blocks from the front of V; yields after each number of blocks, with the rest"""
    yield (), V
    if not V: return
    W = sum(xs); lam = len(L)
    for s in range(len(xs)):
        if V[0] == node(o + sum(xs[:s]), o + W):
            for ev, r in stream_all(l, o, L, xs + (1,), V[1:]): yield (('l', s),) + ev, r
    if V[:lam] == up(o, W, L):
        for n in range(5, len(V) - lam + 1):
            Y = V[lam:lam + n]; A = unr(o - 4 + lam, dn(o, W, Y))
            if up(o, W, rel(o - 3, o - 4 + lam, A)) == Y and tape(l, A):
                for ev, r in stream_all(l, o, L, xs + (lam + n,), V[lam + n:]): yield (('k', A),) + ev, r

# --- sources
def word(d, n): return tuple(rnd.randrange(d + r) if rnd.random() < .6 or d + r == 0 else d + rnd.randrange(r) if r else rnd.randrange(d) for r in range(n)) if d else ()
def family():
    """kids whose tapes are beginnings of each other: the same move with a word cut at each length"""
    a, b, d = rnd.choice(['s', ('r', 's'), M0]), rnd.choice(['s', M0, ('r', M0)]), rnd.randint(1, 2)
    K = tuple(rnd.choice(['s', ('r', 's'), ('r', ('r', 's')), M0]) for _ in range(d)); w = word(d, rnd.randint(2, 5))
    out = [('m', a, b, K, w[:i]) for i in range(len(w) + 1)]
    return out + [('m', out[-1], 's', (), ())] + [('r', x) for x in out[:2]]
M0 = ('m', 's', 's', (), ())
def source(n):
    if n == 0: return rnd.choice(['s', ('r', 's'), ('r', ('r', 's')), M0, ('r', M0)])
    f = family(); c = lambda: rnd.choice(f) if rnd.random() < .5 else source(rnd.randrange(n))
    d = rnd.randint(0, 3); K = [c() for _ in range(d)]
    if d > 1 and rnd.random() < .5: K[1] = ('r', 's') if K[0] == 's' else K[0]
    p = ('m', c(), c(), tuple(K), word(d, rnd.randint(0, 7)))
    return ('r', p) if rnd.random() < .2 else p
def strip(k, p):
    while p[0] == 'r': p, k = p[1], k + 1
    return k, p

def agree(w, d, KR, ev):
    return all((ev[r] == ('l', w[r] - d)) if w[r] >= d else ev[r] == ('k', KR[w[r]]) for r in range(min(len(w), len(ev))))
import signal
class Late(Exception): pass
def late(*a): raise Late
signal.signal(signal.SIGALRM, late)   # a section whose readings take more than 60 s is counted and left
start = time.time(); seen = set(); worst = 0; bad = []
def one():
    global worst
    c, m = strip(rnd.randrange(2), source(rnd.randint(1, 2)))
    if m == 's' or (c, m) in seen: return
    seen.add((c, m)); assert legal(m); A = R(c, m)
    if len(A) > LIM: C['too long'] += 1; return
    C['sections'] += 1; worst = max(worst, len(A)); A0, Q = R(c, m[1]), R(c, m[2]); w = m[4]; d = len(m[3]); KR = [R(c, k) for k in m[3]]
    # U.2
    if any(fe(r) == 0 and e4(r) == 3 for r in A[1:]): bad.append(('U2', c, m))
    # U.6: every proper place after the base. X is free, so the rows after P need to agree with H only as far as A goes.
    for i in range(len(A0) + 1, len(A)):
        P, Z = A[:i], A[i:]
        if closed(Z): C['U6 places before a row 3'] += 1
        for l in range(5):
            h = H(l, P, slot(P)); q = next((x for x, (r, s) in enumerate(zip(h, Z)) if r != s), None)
            if q is None or q > 0: C['U6 first row agrees'] += 1
            if q is None or q >= len(T(l, 9)) + 4: C['U6 agrees through T and the 4 rows'] += 1
            if q is not None and q >= len(T(l, 9)) + 4 + len(A0): C['U6 agrees also through the renamed base'] += 1
            if q is None:
                C['U6 agrees to the end of A' if len(h) > len(Z) else 'U6 H complete'] += 1
                if tape(l, P): bad.append(('U6', c, m, l, i))
        if closed(Z) and tape(0, P): C['U6 P is a tape, then a row 3'] += 1
    # U.5: all readings of the blocks followed by closed rests X
    o, L = Lof(c, A0, Q); V = A[len(A0) + len(Lr(c, A0, Q, slot(A0))):]; W = len(V)
    follow = [(), T(c, slot(A)), up(o, W, L), up(o, W, L)[:rnd.randrange(1, len(L))]]
    if KR: follow.append(up(o, W, dbl(rnd.choice(KR), L, o))); follow.append(follow[-1] + (node(o, o + W + len(follow[-1])),))
    for X in follow:
        assert closed(X)
        for ev, rest in stream_all(c, o, L, (), V + X):
            if closed(rest):
                C['U5 readings with a closed rest'] += 1
                if not agree(w, d, KR, ev) or len(ev) < len(w) and sum(1 for _ in ev) and not closed(rest): bad.append(('U5', c, m))
            elif not agree(w, d, KR, ev): C['U5 readings that differ, rest not closed'] += 1
    # Theorem A and one reading only
    if len(A) <= 150:
        rs = list(moves(c, A)); C['tapes with all readings listed'] += 1
        if len(rs) != 1 or not agree(w, d, KR, rs[0][3]) or rs[0][1:3] != (len(A0), len(Q)): bad.append(('reading', c, m, len(rs)))
        r = D(monus(len(A), len(T(c, 9)) + 18), c, A)
        if r is None or R(c, r) != A or at(r, c) != at(m, c): bad.append(('parser', c, m))
while time.time() - start < SECS:
    signal.alarm(60)
    try: one()
    except Late: C['sections left after 60 s'] += 1
    signal.alarm(0)
    if bad: print('BAD', bad[:3], flush=True)
print('time', round(time.time() - start), flush=True)
# control: without "X closed" U.5 fails (a kid followed by the renamed rest of a longer kid)
s2 = ('m', 's', 's', ('s',), (0,)); s3 = ('m', 's', 's', ('s',), (0, 1)); a, b = R(0, s2), R(0, s3); assert b[:len(a)] == a
m = ('m', 's', 's', (s3,), (0,)); o, L = Lof(0, F, F); V = R(0, m)[5 + len(L):]
print('control, X not closed: a kid read in', sum(len(ev) == 1 for ev, _ in stream_all(0, o, L, (), V)), 'ways;', 'with a closed rest', sum(len(ev) == 1 and closed(r) for ev, r in stream_all(0, o, L, (), V)))
# U.7
n7 = 0
for _ in range(20000):
    k = rnd.randint(1, 6); d, d1 = rnd.randint(1, 4), rnd.randint(1, 4); vals = [None] * 0
    E = [rnd.choice([at(x, 0) for x in ('s', M0, s2)]) for _ in range(d)]; E1 = [rnd.choice(E) for _ in range(d1)]; w, w1 = [], []
    for r in range(k):
        if r and rnd.random() < .5: s = rnd.randrange(r); w.append(d + s); w1.append(d1 + s)
        else:
            i = rnd.randrange(d1); w1.append(i); w.append(E.index(E1[i]))
    n7 += 1
    if ssum(E, read(d, tuple(w))) != ssum(E1, read(d1, tuple(w1))): bad.append(('U7', w, w1))
C['U7 pairs of words'] = n7
for k, v in C.items(): print(f'{k}: {v}')
print('longest section', worst, 'rows; errors:', len(bad), bad[:2])
