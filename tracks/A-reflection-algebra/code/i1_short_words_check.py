"""Cross-check of the short-row word calculus against blp.py (2026-12-12).

A valid pattern all of whose rows have at most four entries is a word over
('t', a) = (a, i, i+1)/1 and ('q', b, a) = (b, a, i, i+1)/1, slot j at index
j+1, starting with the two base rows ('t', 0), ('q', 0, 1). Names start at 0
and the base rows are ordinary letters. Run from this directory.
"""
import sys, random
from blp import *
BASE = [('t', 0), ('q', 0, 1)]
def enc(w):
    rows = []; steps = []
    for j, x in enumerate(w):
        i = j + 1
        rows.append((x[1], i, i + 1) if x[0] == 't' else (x[1], x[2], i, i + 1)); steps.append(1)
    return tuple(rows), tuple(steps)
def ren(f, x):
    return ('t', f(x[1])) if x[0] == 't' else ('q', f(x[1]), f(x[2]))
def step(w):
    """One call (index 0); None at the base."""
    if len(w) == 2: return None
    x = w[-1]; w0 = w[:-1]
    if x[0] == 't':
        a = x[1]
        if a == 0: return w0
        B = w0[a - 1:]; d = len(B)
        return list(w0) + [ren(lambda y: y if y < a else y + d, z) for z in B]
    b, a = x[1], x[2]; B = w0[a - 1:]; d = len(B)
    if any(b < y < a for z in B for y in z[1:]): return w0
    return list(w0) + [ren(lambda y: y if y < b else (a if y < a else y + d), z) for z in B]
def rawstep(p):
    c = case(p)
    if c == 'zero': return None, c
    if c in ('del', 'successor'): return delete(p), c
    if c == 'M': return M(p), c
    return E(p, 1), c
def randword(n):
    w = list(BASE)
    for j in range(2, 2 + n):
        i = j + 1
        if random.random() < 0.5: w.append(('t', random.randrange(0, i)))
        else:
            a = random.randrange(1, i); b = random.randrange(0, a); w.append(('q', b, a))
    return w
if __name__ == '__main__':
    random.seed(2); bad = 0; cnt = {}
    for t in range(30000):
        w = randword(random.randrange(0, 8))
        p = enc(w); assert is_blp(p), w
        q, c = rawstep(p); cnt[c] = cnt.get(c, 0) + 1
        z = step(w)
        if (q is None) != (z is None) or (q is not None and enc(z) != q):
            bad += 1
            if bad < 4: print('MISMATCH', w, c)
    print('bad', bad, cnt)
    # full runs to the base for all words with two letters above the base
    done = 0; capped = 0
    for i3 in [('t', a) for a in range(3)] + [('q', b, a) for a in range(1, 3) for b in range(a)]:
        for i4 in [('t', a) for a in range(4)] + [('q', b, a) for a in range(1, 4) for b in range(a)]:
            w = BASE + [i3, i4]; n = 0
            while w is not None and n < 2000 and len(w) < 2000:
                w = step(w); n += 1
            if w is None: done += 1
            else: capped += 1
    print('two short rows above the base: finished', done, 'capped', capped)
