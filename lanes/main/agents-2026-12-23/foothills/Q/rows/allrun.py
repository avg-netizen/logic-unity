"""all lists of N kinds with entries 0, 1, none:  python3 allrun.py N LEN"""
import sys, io, contextlib
from itertools import product
from test_words import words
from totest import test
from alllists import tr
N, L = map(int, sys.argv[1:3]); ws = list(words(L, N + 1)); tot = 0; bad = []
for l in product((0, 1, None), repeat=N):
    s = io.StringIO()
    with contextlib.redirect_stdout(s): b = test(tr(list(l)), l, ws, show=1)
    tot += len(ws) - 1
    if b: bad.append(l); print(s.getvalue()[:400], flush=True)
print(N, "kinds, words of <=", L, "letters:", 3 ** N, "lists,", tot, "words; lists with failures:", len(bad), bad[:9], flush=True)
