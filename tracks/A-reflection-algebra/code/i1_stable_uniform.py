"""Independent re-check of the width-uniform stability rule in the Gemini
artifacts of 2026-12-13 (no memo was left with them).

Rule under test, for a row s/l at address k with M = len(s) - l - 2,
a = s[M] (lower cut), b = s[M+1] (upper cut), targets s[M+2 : -2]:
  base root (0,1,2,k,k+1)/2:      2 <_1 k
  base limit (0,1,2,j,k,k+1)/3:   2 <_1 k,  j <_0 k
  otherwise:                      a <_M k,  b <_M k (if b < k),  t <_{M-1} k for targets
One-reflection steps only (limit, and transient steps without completion),
anchor = lower cut of the last row at degree M (0 for a limit), with the
derivation rules of i1_stable_check.py.  Uses blp.py, not Gemini's engine.

    python3 i1_stable_uniform.py [MAXLEN] [STEPS]
"""
import sys, collections
import i1_stable_check as S
from blp import *
from i1_moving_frontier import PATS

S.D = 6

def required(rows, steps):
    out = []
    for k in range(3, len(rows) + 1):
        s, l = rows[k - 1], steps[k - 1]
        if s[:3] == (0, 1, 2) and len(s) == 5 and l == 2: out.append((2, k, 1)); continue
        if s[:3] == (0, 1, 2) and len(s) == 6 and l == 3: out += [(2, k, 1), (s[3], k, 0)]; continue
        M_ = len(s) - l - 2
        if M_ < 0: continue
        a, b = s[M_], s[M_ + 1]
        if a > 0: out.append((a, k, M_))
        if 0 < b < k: out.append((b, k, M_))
        out += [(u, k, max(0, M_ - 1)) for u in s[M_ + 2:-2] if u > 0]
    return out

def check(p):
    rows, steps = p; k = len(rows); t, l = rows[-1], steps[-1]; c = case(p)
    if c == 'limit': a0, n, q = t[3], 0, E(p, 1)
    elif c == 'M':
        q = M(p)
        if q != copied(p): return None
        a0, n = t[-l - 2], len(t) - l - 2
    else: return None
    cl = S.closure(k, required(rows, steps))
    tag = 'limit' if c == 'limit' else 'w%d/%d' % (len(t), l)
    if n >= S.D or (a0, k) not in cl[n]: return (tag, 'anchor relation missing')
    for u, v, m in required(*q):
        tu = 'X' if u < a0 else 'R' if u < k else 'O'; u0 = u if u < k else a0 + (u - k)
        tv = 'X' if v < a0 else 'R' if v < k else 'O'; v0 = v if v < k else a0 + (v - k)
        if tu == 'R' and tv == 'O': ok = m < n and (u0, k) in cl[m] and (v0 == a0 or (a0, v0) in cl[m])
        else: ok = (u0, v0) in cl[m]
        if not ok: return (tag, 'fails at a w%d/%d row, degree %d, %s->%s' % (len(q[0][v - 1]), q[1][v - 1], m, tu, tv))
    return (tag, 'ok')

def run(name, P, maxlen, budget):
    seen = {P}; stack = collections.deque([P]); res = collections.Counter(); done = 0
    while stack and done < budget:
        p = stack.popleft(); rows, steps = p
        r = check(p)
        if r: done += 1; res[r] += 1
        c = case(p)
        kids = [] if c == 'zero' else [delete(p)] if c in ('del', 'successor') else [M(p)] if c == 'M' else [E(p, 1), E(p, 2)]
        for q in kids:
            if length(q) <= maxlen and q not in seen: seen.add(q); stack.append(q)
    print(f'{name}: {done} steps checked (length <= {maxlen})')
    for key, n in sorted(res.items()): print('   ', key, n)

if __name__ == '__main__':
    maxlen = int(sys.argv[1]) if len(sys.argv) > 1 else 26
    budget = int(sys.argv[2]) if len(sys.argv) > 2 else 1500
    run('Floor.F', PATS['five'], maxlen, budget)
    run('two-pair tape', PATS['pair'], maxlen, budget)
