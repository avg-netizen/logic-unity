"""Mechanical check of the stable-ordinal conditions of A-R804 on concrete steps.

For a book P with last row at address k, a representation is an increasing
map to ordinals satisfying, per row, relations u <_m k (m = 0, 1, 2).  A
one-reflection step (Hunter, Lemma 2.6) fixes the rows before an anchor a0,
reflects the rows [a0, k) below f(a0), and gives the copied rows the old
ordinals of their sources.  This script derives, for each concrete limit,
entry, root and node step met below a start pattern, whether every relation
required of the child follows from those of the parent by:
  transitivity, lowering of degree, Sigma_1 absoluteness (a <_0 c and
  a < b < c give a <_0 b), comparability (a <_m c, b <_m c, a < b give
  a <_m b), and the five clauses of the reflection lemma.
Pair and cap steps are not covered (they need two reflections).  A failure
is a relation the rules do not derive, not a refutation of rank existence.

    python3 i1_stable_check.py NAME [MAXLEN] [STEPS]
"""
import sys, collections
from blp import *
from i1_moving_frontier import PATS

D = 3   # degrees 0, 1, 2

def kind_row(rows, k):
    s = rows[k - 1]; n = len(s)
    if n == 4:
        prev = rows[k - 2] if k >= 2 else ()
        if len(prev) == 5 and prev[3] == k - 1 and s[0] == prev[2] and s[1] == k - 1: return 'pair'
        return 'entry'
    return {5: 'root', 6: 'node', 7: 'cap'}.get(n, '?')

def required(rows):
    """Relations (u, v, m): f(u) <_m f(v)."""
    out = []
    for k in range(3, len(rows) + 1):
        s = rows[k - 1]; kd = kind_row(rows, k)
        if kd == 'entry': out.append((s[1], k, 1))
        elif kd == 'pair': out += [(s[0], k, 2), (s[1], k, 1)]
        elif kd == 'root':
            if s[:3] == (0, 1, 2): out.append((2, k, 1))
            else: out += [(s[1], k, 1), (s[2], k, 1)]
        elif kd == 'node':
            if s[:3] == (0, 1, 2): out += [(2, k, 1), (s[3], k, 0)]
            else: out += [(s[1], k, 1), (s[2], k, 1), (s[3], k, 0)]
    return out

def closure(n, rels):
    R = [set() for _ in range(D)]
    for u, v, m in rels:
        for d in range(m + 1): R[d].add((u, v))
    changed = True
    while changed:
        changed = False
        for m in range(D):
            S = R[m]; new = set()
            succ = collections.defaultdict(set); pred = collections.defaultdict(set)
            for a, b in S: succ[a].add(b); pred[b].add(a)
            for a, b in S:
                for c in succ[b]:
                    if (a, c) not in S: new.add((a, c))
            for c, ps in pred.items():              # comparability
                ps = sorted(ps)
                for i in range(len(ps)):
                    for j in range(i + 1, len(ps)):
                        if (ps[i], ps[j]) not in S: new.add((ps[i], ps[j]))
            if m == 0:                               # Sigma_1 absoluteness
                for a, c in S:
                    for b in range(a + 1, c):
                        if (a, b) not in S: new.add((a, b))
            if new: S |= new; changed = True
    return R

def check_step(p):
    rows, steps = p; k = len(rows); t = rows[-1]; kd = kind_row(rows, k); c = case(p)
    if c == 'limit': a0, n, q = t[3], 0, E(p, 1); src0 = t[3]
    elif c == 'M' and kd in ('entry', 'root', 'node') and t[0] >= 3:
        a0, n, q = t[1], 1, M(p); src0 = t[1]
    else: return None
    cl = closure(k, required(rows))
    if (a0, k) not in cl[n]: return (kd if c == 'M' else 'limit', 'anchor relation missing', (a0, k, n))
    qrows = q[0]
    def term(u):
        if u < a0: return ('X', u)
        if u < k: return ('R', u)
        return ('O', src0 + (u - k))
    for u, v, m in required(qrows):
        (tu, u0), (tv, v0) = term(u), term(v)
        if tu == 'R' and tv == 'O':
            ok = m < n and (u0, k) in cl[m] and (v0 == a0 or (a0, v0) in cl[m])
        else:
            ok = (u0, v0) in cl[m]
        if not ok:
            return (kd if c == 'M' else 'limit', f'{tu}->{tv}', (u, v, m), kind_row(qrows, v))
    return (kd if c == 'M' else 'limit', 'ok')

def main():
    name = sys.argv[1]; maxlen = int(sys.argv[2]) if len(sys.argv) > 2 else 36
    budget = int(sys.argv[3]) if len(sys.argv) > 3 else 4000
    P = PATS[name]; seen = {P}; stack = [P]; res = collections.Counter(); ex = {}; done = 0
    while stack and done < budget:
        p = stack.pop(); rows, steps = p
        r = check_step(p)
        if r:
            done += 1; key = r[:2] + (r[3],) if len(r) > 3 else r[:2]; res[key] += 1
            if r[1] != 'ok': ex.setdefault(key, (p, r))
        c = case(p)
        kids = [] if c == 'zero' else [delete(p)] if c in ('del', 'successor') else [M(p)] if c == 'M' else [E(p, 1), E(p, 2)]
        for q in kids + [(rows[:j], steps[:j]) for j in range(3, len(rows))]:
            if length(q) <= maxlen and q not in seen: seen.add(q); stack.append(q)
    print(f'{name}: {done} one-reflection steps checked (length <= {maxlen})')
    for key, nn in sorted(res.items()): print('  ', key, nn)
    for key, (p, r) in list(ex.items())[:4]:
        print('   failing step', r, '\n     pattern rows 3..:', ' '.join('%s/%d' % (','.join(map(str, s)), l) for s, l in zip(p[0][2:], p[1][2:])))

if __name__ == '__main__':
    main()


def check_pair(p):
    """Pair over its root, followed by the cap's call: two reflections below
    f(z) at degree 2 (A-R804).  Terms: X (< z, fixed), R1 (rows z..i, first
    reflection), N (the new node at i+1, second reflection of f(i)), O (copy
    rows, old ordinals of their sources in [z, i))."""
    rows, steps = p; k = len(rows)
    if kind_row(rows, k) != 'pair' or case(p) != 'M': return None
    z, i = rows[-1][0], rows[-1][1]
    q1 = M(p)
    if len(q1[0][-1]) != 7: return ('pair', 'child does not end in a cap')
    if case(q1) != 'M': return ('pair', 'cap deletes (child is the frame)')
    q = M(q1); qrows = q[0]
    cl = closure(k, required(rows))
    if (z, k) not in cl[2]: return ('pair', 'anchor relation missing')
    def term(u):
        if u < z: return ('X', u)
        if u <= i: return ('R', u)
        if u == i + 1: return ('N', i)
        return ('O', z + (u - (i + 2)))
    def below(t, u0, m):      # term <_m f(z), from clause 5 of a reflection
        return m < 2 and (u0, k) in cl[m]
    for u, v, m in required(qrows):
        (tu, u0), (tv, v0) = term(u), term(v)
        if tu in ('R', 'N') and tv == 'O':
            ok = below(tu, u0, m) and (v0 == z or (z, v0) in cl[m])
        elif tu == 'R' and tv == 'N':
            ok = below('R', u0, m) and (below('N', v0, m) or m == 0)
        elif tu == 'X' and tv == 'N':
            ok = (u0, i) in cl[m]
        else:
            ok = (u0, v0) in cl[m]
        if not ok: return ('pair', f'{tu}->{tv}', (u, v, m), kind_row(qrows, v))
    return ('pair', 'ok')
