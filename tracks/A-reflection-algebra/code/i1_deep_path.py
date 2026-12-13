"""Follow one long raw path below a pattern and record row types met.

Limit calls take 2^(m+1) copies with m drawn from a fixed cycle.  Reports
the widest row, the row types, and how many names each transient step
moves.  Bounded exploration, not a proof.

    python3 i1_deep_path.py NAME STEPS [MAXLEN] [CYCLE e.g. 0,1,0,0]
"""
import sys, collections
from blp import *
from i1_moving_frontier import PATS
from i1_row_types import rtype, moved

def main():
    name = sys.argv[1]; steps = int(sys.argv[2])
    maxlen = int(sys.argv[3]) if len(sys.argv) > 3 else 3000
    cyc = [int(x) for x in sys.argv[4].split(',')] if len(sys.argv) > 4 else [0]
    p = PATS[name]; types = collections.Counter(); mv = collections.Counter()
    cases = collections.Counter(); first = {}; nl = 0; n = 0; longest = 0
    while n < steps:
        c = case(p); cases[c] += 1
        if c == 'zero': break
        t = rtype(p[0][-1], p[1][-1]); types[t] += 1; first.setdefault(t, (n, p[0][-1], p[1][-1], length(p)))
        if c in ('del', 'successor'): p = delete(p)
        elif c == 'M':
            mv[moved(p)] += 1; p = M(p)
        else:
            p = E(p, 2 ** (cyc[nl % len(cyc)] + 1)); nl += 1
        n += 1; longest = max(longest, length(p))
        if length(p) > maxlen: print('  stopped: length beyond', maxlen); break
    print(f'{name} cycle {cyc}: {n} steps, final length {length(p)}, longest {longest}')
    print('  cases:', dict(cases)); print('  names moved at transient steps:', dict(sorted(mv.items())))
    for t, k in sorted(types.items()):
        print(f'  last-row type {t}: {k}   first at step {first[t][0]}: {first[t][1]}/{first[t][2]} (length {first[t][3]})')

if __name__ == '__main__':
    main()
