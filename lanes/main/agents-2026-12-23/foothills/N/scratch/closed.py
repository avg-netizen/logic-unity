"""Two letters 0<1, F = F(0) closed under parts and regular: words readable from some state of a partial
deterministic graph.  Sorts F into: rare (no 0 on a loop: ends, wf_of_rare); top (F has all beginnings of a word greater
than its tails: runs without end, FoothillLyndon.two); rest (conjecture: ends).  For the rest: longest chains of last visits."""
import itertools, sys
def langs(n, L=9):
    seen = {}
    for d in itertools.product(range(-1, n), repeat=2*n):
        key = 0; cur = {'': frozenset(range(n))}; W = []
        for _ in range(L):
            nx = {}
            for w, S in cur.items():
                for c in (0, 1):
                    T = frozenset(d[2*q+c] for q in S if d[2*q+c] >= 0)
                    if T: nx[w+str(c)] = T
            W += sorted(nx); cur = nx
        seen.setdefault(tuple(W), d)
    return list(seen.values())
def classify(d, n):
    step = lambda q, c: d[2*q+c]
    reach = []
    for q in range(n):
        S = {q}; st = [q]
        while st:
            p = st.pop()
            for c in (0, 1):
                r = step(p, c)
                if r >= 0 and r not in S: S.add(r); st.append(r)
        reach.append(S)
    comp = lambda p, q: q in reach[p] and p in reach[q]
    loops0 = any(step(q, 0) >= 0 and comp(q, step(q, 0)) for q in range(n))
    if not loops0: return 'rare'
    for q in range(n):                       # two ways round: branching inside a component
        if all(step(q, c) >= 0 and comp(q, step(q, c)) for c in (0, 1)): return 'top'
    for q0 in range(n):
        u = []; q = q0
        while True:                          # the only loop through q0, if any
            c = [c for c in (0, 1) if step(q, c) >= 0 and comp(q, step(q, c))]
            if not c: break
            u.append(c[0]); q = step(q, c[0])
            if q == q0: break
        if not u or q != q0: continue
        M = max(u[i:]+u[:i] for i in range(len(u)))
        S = {(q, 0) for q in range(n)}; st = list(S)
        while st:
            q, i = st.pop()
            if M[i] == 0 and step(q, 1) >= 0 and q0 in reach[step(q, 1)]: return 'top'
            r = (step(q, M[i]), (i+1) % len(u))
            if r[0] >= 0 and r not in S: S.add(r); st.append(r)
    return 'rest'
def inF(d, n, w):
    S = set(range(n))
    for c in w:
        S = {d[2*q+c] for q in S if d[2*q+c] >= 0}
        if not S: return False
    return True
def chain(d, n, start, N, budget):
    """longest chain of last visits in words x of length <= N that begin with start, whose last place is the first visit (a 0)"""
    best = 0; nodes = 0; st = [(tuple(start), 0)]
    while st and nodes < budget:
        x, dep = st.pop(); nodes += 1; best = max(best, dep); j = len(x)-1
        S = None
        for r in range(j, -1, -1):
            if not inF(d, n, x[r:j]): break  # closed under parts
            p = x[r:]
            if 1 not in p: continue
            y = list(x)
            while len(y) < N:
                c = y[len(y)-len(p)]
                if c == 1: st.append((tuple(y)+(0,), dep+1))
                y.append(c)
    return best, not st
if __name__ == '__main__':
    n = int(sys.argv[1]); Ns = list(map(int, sys.argv[2].split(','))); ell = int(sys.argv[3]); B = int(sys.argv[4])
    G = langs(n); cl = {}
    for d in G: cl.setdefault(classify(d, n), []).append(d)
    print('states', n, {k: len(v) for k, v in cl.items()}); sys.stdout.flush()
    for kind in (('rest',) if len(sys.argv) > 6 else ('top', 'rest')):
        tab = {}
        for d in cl.get(kind, [])[:int(sys.argv[5])]:
            res = []; full = True
            for N in Ns:
                m = 0
                for l in range(1, ell+1):
                    for s in itertools.product((0, 1), repeat=l-1):
                        b, f = chain(d, n, s+(0,), N, B); m = max(m, b); full &= f
                res.append(m)
            tab.setdefault((tuple(res), full), []).append(d)
        for k in sorted(tab): print(kind, 'longest chain for lengths', Ns, k[0], 'all searched' if k[1] else 'budget', len(tab[k]), tab[k][0])
        sys.stdout.flush()
