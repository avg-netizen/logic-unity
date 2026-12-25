"""ribbon2.py: checks Proposition 2 of ../NOTE.md. tape2(P, pos, h) is ribbon.tape with two changes: port 1 of a zero column is a successor row,
port 1 of a column with row-0 parent c is a limit row that points to port 0 of c. pos[j] is the row number of port 0 of column j; between two
bands there may be further rows (0,i,i+1)/1."""
from ribbon import *

def tape2(P, pos, h):
    n = (pos[-1] + h) if P else 2
    rows, steps = [(0, i, i + 1) for i in range(1, n + 1)], [1] * n; rows[0], rows[1] = (0, 1, 2), (0, 1, 2, 3)
    for j, col in enumerate(P):
        i = pos[j] + 1
        if col: rows[i - 1], steps[i - 1] = (0, 1, 2, pos[col[0]], i, i + 1), 3
        else: rows[i - 1], steps[i - 1] = (0, 1, 2, i, i + 1), 2
        for k in range(2, len(col) + 1):
            c, i = pos[col[k - 1]], pos[j] + k
            rows[i - 1], steps[i - 1] = tuple(range(c, c + k + 1)) + tuple(range(pos[j], i + 2)), k + 1
    return tuple(rows), tuple(steps)

def dele(p, st):
    while Q.case(p) == 'del': p = Q.delete(p); st['del'] += 1
    return p

def macro2(P, pos, h, st, m):
    """one expansion of P, replayed on the tape; m is the index of Qi's E at a limit row"""
    p = tape2(P, pos, h); assert Q.is_blp(p); col, x = P[-1], len(P) - 1
    p = dele(p, st); case = Q.case(p); st[case] += 1
    assert case == ('successor' if not col else 'limit' if len(col) == 1 else 'M')
    if not col: p = Q.delete(p); R, e = P[:-1], pos[:-1]
    else:
        c = col[-1]
        if len(col) == 1: n, d = 2 ** m - 1, pos[x] + 1 - pos[c]; p = Q.E(p, m)
        else:
            n, d = 1, pos[x] - pos[c]; q = Q.M(p); assert norm(q) == norm(Q.copied(p)), 'a completion adds rows'; p = q
        R = expand(P, n); e = pos[:-1] + [pos[v] + i * d for i in range(1, n + 1) for v in range(c, x)]
    assert norm(dele(p, st)) == norm(dele(tape2(R, e, h), dict(st))), (P, pos, h, m); return R, e

if __name__ == '__main__':
    rng = random.Random(2); st = dict.fromkeys(('del', 'successor', 'limit', 'M'), 0); n = moved = 0
    for _ in range(3000):
        h = rng.randint(1, 5); P = rnd(rng, h); e = [3 + j * (h + 1) for j in range(len(P))]
        for _ in range(12):
            if not P or len(P) > 45: break
            P, e = macro2(P, e, h, st, rng.randint(1, 2)); n += 1; moved += e != [3 + j * (h + 1) for j in range(len(P))]
    print('expansions of random matrices, each replayed on the second tape:', n, st, '; with further rows between bands:', moved)
    K = 2; S = [[]] + [[j] * K for j in range(3)]; t = tape2(S, [3 + j * (K + 1) for j in range(4)], K)
    assert Q.is_blp(t); print('R_2, %d rows:' % len(t[0]), Q.show(t))
