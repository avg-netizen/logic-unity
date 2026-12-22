# Ranks of small stem tapes with a non-shell row in which no deletion was found (u1.py), and of
# the omega-pointer tape over them.  Budgeted evaluator; limits shown by their first 3 children.
import sys, collections
sys.argv = ['u1.py', '0']
exec(open('u1.py').read().split("print('control root tape:'")[0])
sys.setrecursionlimit(100000)
BUD = [0]
def rank(P, depth=0):
    BUD[0] += 1
    if BUD[0] > 3000 or depth > 300: return '?'
    c = case(P)
    if c == 'zero': return 0
    if c == 'del': return ('DEL', rank(P[:-1], depth + 1))
    if c == 'successor':
        r = rank(P[:-1], depth + 1)
        return r + 1 if isinstance(r, int) else ('succ', r)
    if c == 'M':
        Q = M(P)
        return '?' if Q is None else rank(Q, depth + 1)
    kids = []
    for m in range(3):
        Q = E(P, m + 1)
        if Q is None: return 'undef'
        kids.append(rank(Q, depth + 1))
    return ('lim',) + tuple(kids)
cands = []
def rec(P, depth, RMAX):
    if depth > 0 and not all(shell(r) for r in P[3:]) and not finds_del(P): cands.append(P)
    if depth == RMAX: return
    for r in rows_at(len(P) + 1): rec(P + [r], depth + 1, RMAX)
rec(list(stem), 0, 2)
tally = collections.Counter()
shown = 0
for P in cands:
    BUD[0] = 0; a = rank(P)
    Q = base + P[2:] + [nodeRow(3, len(P) + 1)]
    BUD[0] = 0; o = rank(Q) if case(Q) == 'limit' else ('case', case(Q))
    tally[(str(a)[:40], str(o)[:60])] += 1
    if shown < 14:
        shown += 1; print(P[3:], '| rank', str(a)[:60], '| omegaPointer:', str(o)[:80], flush=True)
print(len(cands), 'tapes; distribution (rank, omega-pointer children):')
for k, v in tally.most_common(14): print('  ', v, k)
