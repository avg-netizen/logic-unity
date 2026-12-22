# For the 7-row unstable isolated tapes base ++ D found by t3.py: the rank of base ++ D and the
# ranks of the first children of omegaPointer D (the pattern a*2, a*4, a*8 means a*omega).
# Rank evaluator with a call budget per tape; '?' = budget exhausted or M undefined.
import sys
sys.setrecursionlimit(100000)
exec(open('t3.py').read().split("ctrl = stem + factorRows")[0])
BUD = [0]
def rank(P, depth=0):
    BUD[0] += 1
    if BUD[0] > 4000 or depth > 200: return '?'
    c = case(P)
    if c == 'zero': return 0
    if c == 'del': return rank(P[:-1], depth + 1)
    if c == 'successor':
        r = rank(P[:-1], depth + 1)
        return r + 1 if isinstance(r, int) else '?'
    if c == 'M':
        Q = M(P)
        return '?' if Q is None else rank(Q, depth + 1)
    kids = []
    for m in range(3):
        Q = E(P, m + 1)
        if Q is None: return 'undef'
        kids.append(rank(Q, depth + 1))
    return ('lim',) + tuple(kids)
level = [list(base)]
found = []
while level and not found:
    nxt = []
    for P in level:
        for r in shell_rows(len(P) + 1):
            Q = P + [r]
            if not stable(Q): found.append(Q)
            else: nxt.append(Q)
    level = nxt
import collections
tally = collections.Counter()
shown = 0
for P in found:
    BUD[0] = 0; a = rank(P)
    Q = P + [nodeRow(3, len(P) + 1)]
    BUD[0] = 0; o = rank(Q)
    dels = any(case(P[:k]) == 'del' for k in range(3, len(P) + 1))
    key = (str(a), str(o))
    tally[key] += 1
    if shown < 8 and a != '?':
        shown += 1
        print(P[2:], '| rank', a, '| omegaPointer children', o, '| a prefix has case del:', dels)
print(len(found), 'tapes;', 'distribution of (rank of base++D, children of omegaPointer D):')
for k, v in tally.most_common(12): print('  ', v, k)
