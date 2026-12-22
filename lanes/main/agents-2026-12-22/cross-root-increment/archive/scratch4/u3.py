# The small non-isolated stem tapes of u2.py that have a finite rank computed without any
# deletion: list them with their unary chain, and evaluate the omega-pointer tape over them
# with a larger budget.
import sys
exec(open('u2.py').read().split("tally = collections.Counter()")[0])
def chain(P):
    out = []
    X = P
    for _ in range(200):
        c = case(X); out.append((c, len(X)))
        if c in ('zero', 'limit', 'del'): break
        X = rawStep(X, 0)
        if X is None: out.append(('undef', 0)); break
    return out
good = []
for P in cands:
    BUD[0] = 0; a = rank(P)
    if isinstance(a, int): good.append((P, a))
print(len(good), 'tapes with a finite rank and no deletion in the unary chain')
for P, a in good:
    ch = chain(P)
    print(P[3:], 'rank', a, '| chain cases:', ''.join(c[0][0] for c in ch), '| longest tape in chain', max(c[1] for c in ch))
    nonshell = [r for r in P[3:] if not shell(r)]
    Q = base + P[2:] + [nodeRow(3, len(P) + 1)]
    kids = []
    for m in range(3):
        BUD[0] = -200000
        C = E(Q, m + 1)
        kids.append(rank(C) if C is not None else 'undef')
    print('    non-shell rows', nonshell, '| omegaPointer children ranks', [str(k)[:50] for k in kids], flush=True)
