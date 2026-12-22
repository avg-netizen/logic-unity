# Smallest valid tapes base ++ D with D isolated (every row a shell) and base ++ D NOT stable:
# a suitable row r = (s, l) whose completion chain is not trivial.
# Bound: at most ROWS rows in total; rows enumerated by the syntax rules.
# Control: stem ++ factorRows must come out isolated and stable.
import sys, itertools
from tapes import *
ROWS = 8
def step_ok(n, l):
    return (n % 2 == 1 and 2*l + 1 == n) or (n == 4 and l == 1) or (n > 4 and n % 2 == 0 and (2*l == n or 2*l + 2 == n))
def shell_rows(i):
    out = []
    hi = list(range(3, i))
    for k in range(0, len(hi) + 1):
        for c in itertools.combinations(hi, k):
            for pre in ((), (0,1,2)):
                t = pre + c + (i, i + 1)
                if len(t) < 3: continue
                for l in range(1, len(t)):
                    if not step_ok(len(t), l): continue
                    if pre:
                        z = len(c) + 2
                        if not ((z == 2 and l == 2) or (z == 3 and l == 3) or (l >= 3 and l + 2 <= z)): continue
                    out.append((t, l))
    return out
def suitable(s): return len(s) > 3 and len(s) % 2 == 1
def triv(q, r):
    s, l = r
    xs = chainXs(q, getD(s, l-1), getD(s, l), getD(s, l))
    return xs[1:][:-1] == []
def stable(P): return all(triv(P, r) for r in P if suitable(r[0]))
ctrl = stem + factorRows
print('control: stem ++ factorRows stable', stable(ctrl), flush=True)
found = []
def grow(P):
    if found and len(P) > len(found[0]): return
    if len(P) >= 3 and not stable(P):
        found.append(P); return
    if len(P) >= ROWS: return
    for r in shell_rows(len(P) + 1):
        grow(P + [r])
import collections
# breadth-first by length
level = [list(base)]
count = 0
while level and not found:
    nxt = []
    for P in level:
        for r in shell_rows(len(P) + 1):
            Q = P + [r]; count += 1
            if not stable(Q): found.append(Q)
            else: nxt.append(Q)
    if len(level[0]) + 1 >= ROWS: break
    level = nxt
    print('rows', len(level[0]) if level else None, 'stable isolated tapes', len(level), flush=True)
print('tapes examined', count, '; unstable isolated tapes at the first length where any occurs:', len(found))
for P in found[:6]:
    print(len(P), 'rows:', P[2:])
    Q = P + [nodeRow(3, len(P) + 1)]
    print('   omegaPointer D: case', case(Q), '; case of base ++ D:', case(P))
