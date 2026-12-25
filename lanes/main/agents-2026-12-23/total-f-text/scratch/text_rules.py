"""text_rules.py: the rules of ../TEXT.md, sections 2 and 5, written again from the words of the text alone (1-based entries),
and compared with the project's blp.py on random tapes, and with ribbon2.py for the tape of a matrix."""
import random, sys
from examples import Q, tape2, T as tapeT, expand
from ribbon import rnd
def kind(rows, steps):
    s, l = rows[-1], steps[-1]
    if len(rows) == 2: return 'zero'
    if s[:3] == (0,1,2) and len(s) == 5: return 'successor'
    if s[:3] == (0,1,2) and len(s) == 6 and l == 3: return 'limit'
    return 'other'
def copy(rows, steps):
    n, t, l = len(rows), rows[-1], steps[-1]
    if n == 2 or len(t) < l+2: return None
    a, z = t[-l-2], t[-l-1]                       # a..z-1 is the block
    if a == 0: return None
    out, st = list(rows[:-1]), list(steps[:-1])
    for i in range(a, z):
        new = []
        for x in rows[i-1]:
            if x < t[0]: new.append(x)
            elif x < a:
                if x not in t: return None
                new.append(t[t.index(x)+l])
            else: new.append(x+n-a)
        out.append(tuple(new)); st.append(steps[i-1])
    return tuple(out), tuple(st)
def complete(rows, steps):
    i = len(rows)
    while i >= 1:
        s, l = rows[i-1], steps[i-1]
        if len(s) % 2 == 1 and len(s) > 3:
            lo, x, ins = s[l-1], rows[s[l]-1][-3], []
            while x > lo: ins.insert(0, x); x = rows[x-1][-3]
            u = len(ins)
            if u:
                new = [s[:l]+tuple(ins[:r])+s[l:-1]+tuple(range(i+1,i+r+1)) for r in range(1,u+1)]
                new.append(s[:l]+tuple(ins)+s[l:-1]+tuple(range(i+1,i+u+2)))
                ns = [l+r for r in range(1,u+1)]+[l+u]
                rest = [tuple(x+u if x > i else x for x in q) for q in rows[i:]]
                rows, steps = tuple(rows[:i-1])+tuple(new)+tuple(rest), tuple(steps[:i-1])+tuple(ns)+tuple(steps[i:])
        i -= 1
    return rows, steps
def E(p, m):
    a = p[0][-1][-3]; rows, steps = p[0][:-1], p[1][:-1]
    for _ in range(m): n = len(rows); rows, steps = copy(rows+((a,n+1,n+2),), steps+(1,))
    return rows, steps
def call(p, m):
    k = kind(*p)
    if k == 'zero': return 'zero', None
    c = copy(*p)
    if c is None: return 'del', (p[0][:-1], p[1][:-1])
    if k == 'successor': return k, (p[0][:-1], p[1][:-1])
    if k == 'limit': return k, E(p, m)
    return 'M', complete(*c)
def matrix_tape(P, K):
    """section 5: band of column j = rows D_j .. D_j+K, D_j = 3+j(K+1)"""
    D = [3+j*(K+1) for j in range(len(P))]; rows, steps = [(0,1,2),(0,1,2,3)], [1,1]
    for j, col in enumerate(P):
        for k in range(K+1):
            i = D[j]+k
            if k == 0 or (k >= 2 and k > len(col)): r, l = (0,i,i+1), 1
            elif k == 1: r, l = ((0,1,2,D[col[0]],i,i+1),3) if col else ((0,1,2,i,i+1),2)
            else: c = D[col[k-1]]; r, l = tuple(range(c,c+k+1))+tuple(range(D[j],i+2)), k+1
            rows.append(r); steps.append(l)
    return tuple(rows), tuple(steps)
def random_tape(rng):
    p = Q.ZERO
    for i in range(3, rng.randint(3,9)+1):
        s = tuple(sorted(rng.sample(range(i), rng.randint(1,min(i,5)))))+(i,i+1); n = len(s)
        p = p[0]+(s,), p[1]+(((n-1)//2) if n % 2 else 1 if n == 4 else rng.choice((n//2,n//2-1)),)
    return p
if __name__ == '__main__':
    rng = random.Random(3); st = {}; comp = 0
    for _ in range(20000):
        p = random_tape(rng); assert Q.is_blp(p)
        for _ in range(12):
            m = rng.randint(1,2); k, q = call(p, m); assert k == Q.case(p), p
            if k == 'zero' or len(q[0]) > 60: break
            r = Q.E(p,m) if k == 'limit' else Q.M(p) if k == 'M' else Q.delete(p); assert q == r, p
            st[k] = st.get(k,0)+1; comp += k == 'M' and q != copy(*p); p = q
    print('rules of the text = blp.py on', st, '; M with rows added by completion:', comp)
    n = 0
    for _ in range(3000):
        K = rng.randint(1,5); P = rnd(rng,K); assert matrix_tape(P,K) == tapeT(P,K); n += 1
    print('tapes of matrices as in the text = ribbon2.tape2:', n)
