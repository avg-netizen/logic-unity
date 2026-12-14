"""Option 1, piece 3 scoping (A-R974): compare the raw walk below the level-one child
block (the pattern AstraA3 ranks at omega^omega + SVO) with the walk below the inner
child block that seven M calls produce on `compact 2` (Gemini G8).

Walk: del -> delete, successor -> E(.,0), limit -> E(.,m), M -> M.  At each step the
signature of the pattern is (case, width of last row, step of last row, number of
entries of the last row that are >= the block offset).  The two walks are compared
signature by signature; the first difference is printed with both patterns.
"""
import sys
from blp import *

Z = ((0, 1, 2), (0, 1, 2, 3))
def mk(rows): return (Z + tuple(r for r, _ in rows), (1, 1) + tuple(l for _, l in rows))

def child_block(a):
    return [((0,1,2,a,a+1),2), ((0,1,2,a,a+1,a+2),3), ((a,a+1,a+2,a+3),1),
            ((a,a+1,a+2,a+3,a+4),2), ((a,a+1,a+2,a+3,a+4,a+5),3), ((0,1,2,a+4,a+5,a+6),3)]

A = mk([((0,1,2,3,4),2), ((0,1,2,3,4,5),3)] + child_block(5))
compact2 = mk([((0,1,2,3,4),2),((0,1,2,3,4,5),3),((3,4,5,6),1),((3,4,5,6,7),2),((5,6,7,8),1),
               ((3,4,5,8,9),2),((5,8,9,10),1)])
B = compact2
for _ in range(7): B = M(B)

def step(p, m):
    c = case(p)
    if c == 'zero': return None
    if c == 'del': return delete(p)
    if c == 'successor': return E(p, 0)
    if c == 'limit': return E(p, m)
    return M(p)

def sig(p, a):
    r = p[0][-1]
    return (case(p), len(r), p[1][-1], sum(1 for x in r if x >= a))

def run(m, N):
    p, q = A, B
    for i in range(N):
        sp, sq = sig(p, 5), sig(q, 8)
        if sp != sq:
            return i, p, q, sp, sq
        p, q = step(p, m), step(q, m)
        if p is None or q is None:
            return i, p, q, 'end', 'end'
        if length(p) > 4000 or length(q) > 4000:
            return i, None, None, 'cap', 'cap'
    return N, None, None, 'same', 'same'

if __name__ == '__main__':
    assert is_blp(A) and is_blp(B)
    print('A', show((A[0][2:], A[1][2:])))
    print('B', show((B[0][2:], B[1][2:])))
    for m in (1, 2, 3):
        i, p, q, sp, sq = run(m, int(sys.argv[1]) if len(sys.argv) > 1 else 3000)
        print(f'm={m}: walks agree for {i} steps; then', sp, sq)
        if p is not None and q is not None and sp not in ('end',):
            print('   level one tail:', show((p[0][-6:], p[1][-6:])), 'len', length(p))
            print('   level two tail:', show((q[0][-6:], q[1][-6:])), 'len', length(q))


# ---- second comparison: M calls made transparent --------------------------------------
def mnf(p, cap=200):
    """Apply M until the case is not M (M does not change the rank)."""
    k = 0
    while case(p) == 'M':
        p = M(p); k += 1
        if k > cap or length(p) > 4000: return None, k
    return p, k

def run_mnf(m, N):
    p, _ = mnf(A); q, _ = mnf(B)
    hist = []
    for i in range(N):
        if p is None or q is None: return i, p, q, 'cap', 'cap', hist
        cp, cq = case(p), case(q)
        hist.append((cp, cq))
        if cp != cq: return i, p, q, cp, cq, hist
        if cp == 'zero': return i, p, q, 'end', 'end', hist
        p, kp = mnf(step(p, m)); q, kq = mnf(step(q, m))
    return N, None, None, 'same', 'same', hist

if __name__ == '__main__':
    print('--- with M calls transparent ---')
    for m in (1, 2):
        i, p, q, sp, sq, hist = run_mnf(m, int(sys.argv[1]) if len(sys.argv) > 1 else 3000)
        print(f'm={m}: cases agree for {i} steps; then', sp, sq)
        if p is not None and q is not None:
            print('   level one tail:', show((p[0][-5:], p[1][-5:])), 'len', length(p))
            print('   level two tail:', show((q[0][-5:], q[1][-5:])), 'len', length(q))


# ---- third check: random walks, and what the exposed header does ----------------------
def random_walks(n_walks, depth, seed=7):
    import random
    rng = random.Random(seed)
    agree = 0; first = {}; steps_total = 0
    for _ in range(n_walks):
        p, _ = mnf(A); q, _ = mnf(B)
        for i in range(depth):
            if p is None or q is None: first['cap'] = first.get('cap', 0) + 1; break
            cp, cq = case(p), case(q)
            if cp != cq:
                r = p[0][-1]
                key = (cp, cq, len(r), p[1][-1], r[:3], q[0][-1][:3], len(q[0][-1]), q[1][-1])
                first[key] = first.get(key, 0) + 1
                break
            steps_total += 1
            m = rng.choice((0, 0, 1, 2))
            p, _ = mnf(step(p, m)); q, _ = mnf(step(q, m))
        else:
            agree += 1
    return agree, first, steps_total

if __name__ == '__main__':
    print('--- random walks, M transparent ---')
    agree, first, tot = random_walks(400, 60)
    print('walks with no difference in 60 steps:', agree, '; agreeing steps in all:', tot)
    for k, v in sorted(first.items(), key=lambda kv: -kv[1]):
        print('   first difference', k, 'x', v)
    print('--- the exposed header over compact 1 ---')
    compact1 = (compact2[0][:7], compact2[1][:7])
    h = (compact1[0] + ((3,4,5,8,9),), compact1[1] + (2,))
    print('compact 1 ++ header: case', case(h))
    q, k = mnf(h)
    print('after', k, 'M call(s):', case(q), show((q[0][2:], q[1][2:])))
    for m in (1, 2):
        e = E(q, m)
        print(f'E(., {m}):', case(e), show((e[0][7:], e[1][7:])))
    print('compact 2 tail  :', show((compact2[0][7:], compact2[1][7:])))
