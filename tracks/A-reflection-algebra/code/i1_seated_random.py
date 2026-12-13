"""Random test of the seated-root class in the form used by the Lean file (2026-12-13).

Seated(P): every row has at most five entries; a five-entry row at list index i
is (a, b+1, b+2, b+3, b+4)/2 with i = b+2, P[b] = (a, b+1, b+2)/1 and
P[b+1] = (a, b+1, b+2, b+3)/1; and for a five-entry row at index i and a row of
at most four entries at index j > i, the lower cut of row j is neither i nor i+1.
(The note A-R965 asks that no entry at all be r-1 or r; this is the weaker
condition on the lower cut only.)

Random members are built by appending short rows and seated triples. For one
raw call P -> P' the test checks Seated(P') and that Theta(P') is Theta(P),
Theta(P) without its last row, or the raw child of Theta(P). It counts the two
corner cases: a four-entry terminal that redirects the head of a seated root in
its block, and a terminal whose block starts exactly at the base row of a triple.

    python3 i1_seated_random.py N [SEED]
"""
import sys, random, collections
from i1_fast_path import run
from i1_root_projection import theta
from blp import is_blp

def seated(rows, steps):
    wide = []
    for i, s in enumerate(rows):
        if len(s) > 5: return False
        if len(s) == 5:
            b = i - 2
            if b < 0 or steps[i] != 2: return False
            a = s[0]
            if s != (a, b + 1, b + 2, b + 3, b + 4): return False
            if rows[b] != (a, b + 1, b + 2) or rows[b + 1] != (a, b + 1, b + 2, b + 3): return False
            wide.append(i)
        else:
            lo = s[-3]
            if any(lo == w or lo == w + 1 for w in wide): return False
    return True

def gen(rng):
    rows = [(0, 1, 2), (0, 1, 2, 3)]; steps = [1, 1]
    if rng.random() < 0.8: rows.append((0, 1, 2, 3, 4)); steps.append(2)
    for _ in range(rng.randint(1, 9)):
        n = len(rows) + 1; k = rng.random()
        if k < 0.25:
            a = rng.randrange(0, n)
            cand = (rows + [(a, n, n + 1), (a, n, n + 1, n + 2), (a, n, n + 1, n + 2, n + 3)], steps + [1, 1, 2])
        elif k < 0.6:
            s = rng.randrange(0, n); cand = (rows + [(s, n, n + 1)], steps + [1])
        else:
            s = rng.randrange(1, n); x = rng.randrange(0, s); cand = (rows + [(x, s, n, n + 1)], steps + [1])
        if seated(*cand): rows, steps = list(cand[0]), list(cand[1])
    return rows, steps

if __name__ == '__main__':
    N = int(sys.argv[1]); rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    stat = collections.Counter(); done = 0
    while done < N:
        rows, steps = gen(rng)
        if len(rows) < 3 or not is_blp((tuple(rows), tuple(steps))): stat['not valid, skipped'] += 1; continue
        done += 1
        r = run(rows, steps, 1); r2, s2 = r[4], r[5]
        assert r[0] not in ('limit', 'completion'), (rows, r[0])
        assert seated(r2, s2), ('child not seated', rows, r2)
        T, TS = theta(rows, steps); T2, TS2 = theta(r2, s2)
        t = rows[-1]
        if (T2, TS2) == (T, TS): k = 'same'
        elif (T2, TS2) == (T[:-1], TS[:-1]): k = 'prefix'
        else:
            c = run(T, TS, 1); assert (list(c[4]), list(c[5])) == (T2, TS2), ('projection fails', rows, r2); k = 'child'
        stat[k] += 1
        if k == 'child' and len(t) <= 4:
            lo = t[-3]
            for i in range(lo - 1, len(rows) - 1):
                if len(rows[i]) == 5:
                    if len(t) == 4 and rows[i][0] == t[0]: stat['corner: head of a copied seated root redirected'] += 1
                    if i - 2 == lo - 1: stat['corner: block starts at the base row of a triple'] += 1
    print(N, 'random members;', dict(stat))
