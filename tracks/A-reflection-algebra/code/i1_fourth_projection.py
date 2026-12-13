"""Model check of the projection for seated fourths of span one (2026-12-13, note A-R967).

A *seated fourth of span one* at row n is (h,b,c,n-1,n,n+1)/2 with c = n-2, over
(h,b,c,n-1,n)/2 at row n-1 and (h,b,c,n-1)/1 at row n-2: the rows 2, 3, 4 of the
prefix of p_init, relocated. When it is the last row it copies row n-2 alone and
becomes (n-2,n-1,n,n+1)/1. Theta4 replaces every such row by that four-entry row.

Along random walks (raw calls with limit index 1..3 and prefix cuts) from a start
tape, for each raw call P -> P' at index m the script checks
  * every six-entry step-2 row of P' is again a seated fourth of span one, and
  * Theta4(P') is Theta4(P), or Theta4(P) without its last row, or the raw child
    of Theta4(P) at the same index m.
Bounded evidence only.

    python3 i1_fourth_projection.py WALKS STEPS [SEED]
"""
import sys, random, collections
from blp import *

Z = ((0, 1, 2), (0, 1, 2, 3))
def mk(rows): return (Z + tuple(r for r, _ in rows), (1, 1) + tuple(l for _, l in rows))
T1 = mk([((0,1,2,3,4),2),((0,1,2,3,4,5),2),((0,1,2,5,6),2),((2,5,6,7),1),((2,5,6,7,8),2),((2,5,6,7,8,9),2)])

def seated(p, i):
    s = p[0][i]; n = i + 1
    if len(s) != 6 or p[1][i] != 2: return None
    h, b, c = s[:3]
    return (c == n - 2 and s[3:] == (n - 1, n, n + 1) and p[0][i - 1] == (h, b, c, n - 1, n) and p[1][i - 1] == 2
            and p[0][i - 2] == (h, b, c, n - 1) and p[1][i - 2] == 1)

def in_class(p):
    return all(seated(p, i) is not False for i in range(length(p)))

def theta(p):
    rows = []; ls = []
    for i, (s, l) in enumerate(zip(*p)):
        if len(s) == 6 and l == 2: n = i + 1; rows.append((n - 2, n - 1, n, n + 1)); ls.append(1)
        else: rows.append(s); ls.append(l)
    return (tuple(rows), tuple(ls))

def child(p, m):
    c = case(p)
    if c == 'zero': return None
    if c == 'limit': return E(p, m)
    if c == 'M': return M(p)
    return delete(p)

if __name__ == '__main__':
    walks, steps = int(sys.argv[1]), int(sys.argv[2])
    rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 2)
    assert is_blp(T1) and in_class(T1)
    st = collections.Counter(); fail = None
    for _ in range(walks):
        p = T1
        for _ in range(steps):
            if case(p) == 'zero': break
            m = rng.choice([1, 1, 2, 3])
            q = child(p, m)
            if not in_class(q): fail = ('class left', p, q); break
            tp, tq = theta(p), theta(q)
            if tq == tp: st['same'] += 1
            elif tq == (tp[0][:-1], tp[1][:-1]): st['prefix'] += 1
            elif is_blp(tp) and child(tp, m) == tq: st['child:' + case(p)] += 1
            else: fail = ('projection', p, q); break
            p = q
            if rng.random() < 0.15 and length(p) > 3: p = (p[0][:rng.randrange(3, length(p))],) * 1 + (None,) if False else (p[0][:(k := rng.randrange(3, length(p)))], p[1][:k])
            if length(p) > 400: k = rng.randrange(3, 150); p = (p[0][:k], p[1][:k])
        if fail: break
    print(dict(st))
    if fail:
        print('FAIL', fail[0]); print(' P :', show(fail[1])[-300:]); print(' P\':', show(fail[2])[-400:])
