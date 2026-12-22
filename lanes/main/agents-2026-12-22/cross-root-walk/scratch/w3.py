# All-zero walk from stem ++ X down to stem, for small blocks X.  Bounds STEPS, ROWS.
import sys, time
from tapes import *
STEPS, ROWS = int(sys.argv[1]), int(sys.argv[2])
def kill(P, tgt):
    n = 0; mx = len(P)
    while True:
        if P == tgt: return ('reached after %d steps' % n, mx)
        if not is_prefix(tgt, P): return ('lost prefix at %d' % n, mx)
        if n >= STEPS: return ('NOT FINISHED in %d steps (tape now %d rows)' % (n, len(P)), mx)
        P = rawStep(P, 0); n += 1
        if P is None: return ('dead at %d' % n, mx)
        mx = max(mx, len(P))
        if len(P) > ROWS: return ('tape > %d rows at step %d' % (ROWS, n), mx)
blocks = {}
X = []
for h in range(1, 6):
    X = X + [nodeRow(3 + (h-1), 4 + (h-1))]   # nodeRow 3 4, nodeRow 4 5, ...
    blocks['chain of %d nodes [nodeRow 3 4, nodeRow 4 5, ..]' % h] = list(X)
for k in range(1, 6):
    blocks['factorRows[:%d]' % k] = factorRows[:k]
for name, X in blocks.items():
    P = stem + X
    print(name, [case(stem + X[:i+1]) for i in range(len(X))], kill(P, stem), flush=True)
