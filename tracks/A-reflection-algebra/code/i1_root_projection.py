"""Model check of the root projection (2026-12-13, note A-R965).

Class: every row above the base has at most four entries, or is a *seated root*
(a, b, b+1, b+2, b+3)/2 at row b+2 whose two rows below are (a, b, b+1)/1 and
(a, b, b+1, b+2)/1. The projection Theta replaces every seated root at row r by
(r-1, r, r+1)/1 and leaves the other rows; the result has rows of at most four
entries (short_patterns_ranked applies to it).

Claim checked along single-successor raw paths (blp.py semantics via
i1_fast_path.run): for each call P -> P',
  (a) P' is in the class;
  (b) Theta(P') == Theta(P)                     [terminal seated root, not literal]
   or Theta(P') == Theta(P) minus its last row  [deletion, or literal root]
   or Theta(P') == raw child of Theta(P)        [copy].
Bounded evidence only.

    python3 i1_root_projection.py "ROWS" STEPS
"""
import sys, collections
from i1_fast_path import run, parse

def seated(rows, i):
    """rows[i] (0-based, row index r=i+1) is a seated root."""
    s = rows[i]; r = i + 1
    if len(s) != 5 or i < 2: return False
    a, b = s[0], s[1]
    if s != (a, b, b + 1, b + 2, b + 3) or r != b + 2: return False
    return rows[i - 2] == (a, b, b + 1) and rows[i - 1] == (a, b, b + 1, b + 2)

def in_class(rows, steps):
    for i, s in enumerate(rows):
        if len(s) <= 4: continue
        if not (seated(rows, i) and steps[i] == 2): return False
    return True

def theta(rows, steps):
    R = []; S = []
    for i, s in enumerate(rows):
        if len(s) == 5: R.append((i, i + 1, i + 2)); S.append(1)
        else: R.append(s); S.append(steps[i])
    return R, S

def child(rows, steps):
    r = run(rows, steps, 1)
    return r[4], r[5], r[0]

if __name__ == '__main__':
    rows, steps = parse(sys.argv[1]); cap = int(sys.argv[2])
    kinds = collections.Counter(); n = 0
    while n < cap and len(rows) > 2:
        if not in_class(rows, steps): print('LEFT THE CLASS at call', n); break
        r2, s2, tag = child(rows, steps)
        if tag in ('limit', 'completion'): print('STOP', tag, n); break
        T, TS = theta(rows, steps); T2, TS2 = theta(r2, s2)
        if (T2, TS2) == (T, TS): k = 'same'
        elif (T2, TS2) == (T[:-1], TS[:-1]): k = 'prefix'
        else:
            c = child(T, TS)
            if (list(c[0]), list(c[1])) == (T2, TS2): k = 'child'
            else: print('PROJECTION FAILS at call', n, rows[-3:], '->', r2[-3:]); break
        kinds[k] += 1; rows, steps = r2, s2; n += 1
    print('calls checked', n, dict(kinds), 'final length', len(rows), 'in class', in_class(rows, steps))
