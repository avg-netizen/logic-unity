#!/usr/bin/env python3
"""check.py: the two small lemmas added to finite-paper/PROOF.md on 25 December (9.2, terms of a sum; 12.5 (4), dead scripts) on random small objects,
and the order of the six tapes of 5.6. Uses finite-paper/scratch/text.py and lemmas.py."""
import sys, io, contextlib, pathlib
sys.dont_write_bytecode = True
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]/'finite-paper/scratch')); sys.argv = ['x', 'none']
with contextlib.redirect_stdout(io.StringIO()): from lemmas import *
bad = [0, 0, 0]
def dead(s): return None if s is None or s[0] == 'say' else (s[0], dead(s[1]), dead(s[2]) if s[0] == 'seq' else s[2])
for _ in range(20000):
    x, y = summ(3, False), summ(3, False); bad[0] += any(t not in x and t not in y for t in oplus(x, y))
    s = dead(script(3, [0, 1, 2])); assert not live(s); bad[1] += ssum(['s', 's'], s) != (); bad[2] += cnf(s) is not None
print('failures: terms of a sum, sum of a dead script, notation of a dead script:', bad)
s = 's'; M = lambda K, w: ('m', s, s, tuple(K), tuple(w))
E = [M([], []), M([s], [0]), M([s], [0, 1]), M([s], [0, 0]), M([s, s], [0, 1, 2]), ('m', s, ('r', M([s], [0])), (), ())]
U = [prt(p) for p in E]; v = [at(canon(parse(u)), 0) for u in U]; o = [1, 2, 4, 3, 5, 6]
print('rows', [len(u) for u in U], 'canonical', all(map(code, U)), 'order 1 2 4 3 5 6 (-1: before, 0: the same):', [cmp(v[a-1], v[b-1]) for a, b in zip(o, o[1:])])
