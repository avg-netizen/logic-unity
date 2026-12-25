"""ribbon.py: checks Proposition 1 of ../NOTE.md with the project's Qi operations (tracks/A-reflection-algebra/code/blp.py).
expand: Bashicu expansion in parent form (index 1: one further copy of the bad block). tape(P, h): the tape of a parent matrix."""
import sys, random
sys.dont_write_bytecode = True
sys.path.insert(0, '/home/other/storage/projects/palace2/projects/logic-unity/tracks/A-reflection-algebra/code')
import blp as Q

def expand(P, n=1):
    *stem, last = P
    if not last: return stem
    c, r, x = last[-1], len(last) - 1, len(stem); d = x - c
    out = list(stem)
    for b in range(1, n + 1):
        sh = lambda p, e: p if p < c else p + e
        out.append([sh(p, (b - 1) * d) for p in last[:r]] + stem[c][r:])
        out += [[sh(p, b * d) for p in stem[j]] for j in range(c + 1, x)]
    return out

def tape(P, h):
    w = h + 1; base = lambda j: 3 + j * w
    rows = [((0, 1, 2), 1), ((0, 1, 2, 3), 1)]
    for j, col in enumerate(P):
        for k in range(w):
            i = base(j) + k
            if k == 0 or k > len(col): rows.append(((0, i, i + 1), 1)); continue
            c = base(col[k - 1])
            rows.append((tuple(range(c, c + k + 1)) + tuple(range(base(j), i + 2)), k + 1))
    return tuple(r for r, _ in rows), tuple(l for _, l in rows)

def norm(p): return tuple(tuple(s) for s in p[0]), tuple(p[1])

def macro(P, h, st):
    """from tape(P) run Qi's algorithm up to the tape of expand(P); every step is a deletion or one M"""
    p, goal = tape(P, h), tape(expand(P), h); assert Q.is_blp(p); m = 0
    dels = h + 1 if not P[-1] else h - len(P[-1])
    for _ in range(dels):
        assert Q.case(p) == 'del' and Q.copied(p) is None, (P, Q.case(p)); p = Q.delete(p)
    if P[-1]:
        assert Q.case(p) == 'M', Q.case(p)
        q = Q.M(p); assert norm(q) == norm(Q.copied(p)), 'a completion adds rows'
        p = q; st['M'] += 1
    assert norm(p) == norm(goal), (P, h); st['del'] += dels
    return expand(P)

def rnd(rng, h):
    """random parent matrix: columns nested (an upper parent is an ancestor in each lower row), as in standard matrices"""
    P = [[]]
    for x in range(1, rng.randint(2, 9)):
        col = []; cand = list(range(x))
        while len(col) < h and cand and rng.random() < .8:
            p = rng.choice(cand); col.append(p); r = len(col) - 1
            anc = [p]
            while len(P[anc[-1]]) > r: anc.append(P[anc[-1]][r])
            cand = anc
        P.append(col)
    return P

if __name__ == '__main__':
    rng = random.Random(1); st = {'M': 0, 'del': 0}; n = 0
    for _ in range(1500):
        h = rng.randint(1, 6); P = rnd(rng, h)
        for _ in range(6):
            if not P or len(P) > 40: break
            P = macro(P, h, st); n += 1
    print('expansions of random matrices, each replayed on the tape:', n, st)
    for h in range(1, 4):
        P = [[], [0] * h, [0] * h]; t = 0; st = {'M': 0, 'del': 0}
        while P and t < 400 and len(P) < 120: P = macro(P, h, st); t += 1
        print('triple(%d), %d rows: %s after %d expansions, %s' % (h, 2 + 3 * (h + 1), 'empty' if not P else 'not finished', t, st))
    P = [[], [0], [0]]; print(Q.show(tape(P, 1)))
