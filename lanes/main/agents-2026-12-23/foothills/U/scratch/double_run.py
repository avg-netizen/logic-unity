# NOTE-7.md: sums_run.py with one colour more: D(x) = 'x reaches its double'. A point m marks the position x.2 in the stretch behind x;
# a point x has the colour (node d in place of r) iff its reach contains the mark. 'off' as fourth argument: no colour.
# NOTE-5.md: types for <=_1 over 0, + with + forgotten, computed along the losses gamma[x], class by class.
# Structures are expressions: p (a bare point), A.B, w(A), r(A) (a point that reaches all of A).
# State while gamma runs through the points after x: T = structure (x, gamma], M = structure (y, first x > y that reaches gamma[x]).
#   next point or next tree V:  M -> w(M . r(T)),  T -> T . V.      Limits: M is constant from some place on.
# An w-sum is run until the pair of types repeats, and K rounds more (K is a safety margin, not a proof).
import sys
from functools import lru_cache
from steptypes import tab, empty, add, root, om
sys.setrecursionlimit(10**6)
n = int(sys.argv[1]); H = int(sys.argv[2]); K = int(sys.argv[3]) if len(sys.argv) > 3 else 1
start = 'sums'; colour = not (len(sys.argv) > 4 and sys.argv[4] == 'off')
from steptypes import mk, low
@lru_cache(None)
def rootd(t, names=()):                  # like root, and the first point has the colour (kept as a loop)
    m, (o, R), ch = tab[t]
    at = ((names,) + o if names else o, R | frozenset((a, b) for a in names for g in o + (names,) for b in g))
    if m == 0: return mk(0, at, frozenset())
    return mk(m, at, frozenset([rootd(low(t), tuple(sorted(names + (m,))))] + [rootd(c, names) for c in ch]))
nodes, ids = [], {}
def node(k, *a):
    q = (k,) + a
    if q not in ids: ids[q] = len(nodes); nodes.append(q)
    return ids[q]
P = node('p'); E = node('e'); MK = node('m')
def dot(a, b): return b if a == E else a if b == E else node('.', a, b)
@lru_cache(None)
def ty(x):
    k, *a = nodes[x]
    if k == 'e': return empty(n)
    if k in 'pm': return root(empty(n))
    if k == 'd': return rootd(ty(a[0]))
    if k == '.': return add(ty(a[0]), ty(a[1]))
    return om(ty(a[0])) if k == 'w' else root(ty(a[0]))
age = {}
@lru_cache(None)
def last(x):                             # does the structure have a last point?
    k, *a = nodes[x]
    return True if k in 'epm' else False if k == 'w' else last(a[-1])
D = False
def step(T, M, V, log):
    global D
    if V == MK: assert not last(T)
    if last(T): log.append((ty(M), ty(T), D))
    if V == MK and colour: D = True
    if not last(T): return dot(T, V), M      # x reaches all points before a limit, so it reaches the limit
    M2 = node('w', dot(M, node('d' if D else 'r', T)))
    age[M2] = age.get(M, 0) + 1 if ty(M2) == ty(M) else 0
    return dot(T, V), (M if age[M2] > K else M2)      # after K steps without change keep the expression (else it grows without end)
def run(X, T, M, log):
    k, *a = nodes[X]
    if k == 'e': return T, M
    if k in 'pmrd': return step(T, M, X, log)
    if k == '.':
        T, M = run(a[0], T, M, log); return run(a[1], T, M, log)
    seen = {}; T0 = T; more = None; i = 0
    while True:
        s = (ty(T), ty(M), D)
        if more is None and s in seen: more = (i - seen[s]) * K
        seen.setdefault(s, i)
        if more is not None:
            if more == 0: break
            more -= 1
        T, M = run(a[0], T, M, log); i += 1
    return dot(T0, X), M
W = node('w', P); w0 = P                 # bare w^w: a high enough power of w
while ty(node('w', w0)) != ty(w0): w0 = node('w', w0)
for _ in range(K): w0 = node('w', w0)
init = dot(w0, dot(MK, w0))                                # (y, next limit of powers) is bare
alone = start == 'alone'                # the order alone, to compare with decide.py: same recursion, start with nothing
if alone: init = E
def inits(X, t):                         # types t.(closed initial segments of X), without t itself
    k, *a = nodes[X]
    if k == 'e': return set()
    if k in 'pmrd': return {add(t, ty(X))}
    if k == '.': return inits(a[0], t) | inits(a[1], add(t, ty(a[0])))
    out = set(); seen = set()
    while t not in seen: seen.add(t); out |= inits(a[0], t); t = add(t, ty(a[0]))
    return out
X = init                   # class 0: bare reaches
if start[0] == 'w':
    init = P
    for _ in range(int(start[1:])): init = node('w', init)
    X = init
if start == 'eps':                       # run the order alone first and take its interval as the start
    init, X = E, P
    for _ in range(4): _, X = run(X, E, init, [])
    init = X
for h in range(1, H+1):
    log = []; D = False; T, M = run(X, E, init, log)
    ch = [m for i, (m, *_) in enumerate(log) if i == 0 or log[i-1][0] != m]
    p = ty(M); N = {ty(E)} | {t for _, t, _ in log} | inits(M, ty(E))
    # certificate (valid if the last change was already in the class before): all later losses have types in Q
    j = max([i for i, (m, *_) in enumerate(log) if m != p], default=-1) + 1
    Q = {t for _, t, _ in log[j:]} | {ty(T)}; new = list(Q)
    if colour: assert all(d for *_, d in log[j:]) or h == 1
    rt = rootd if colour else root
    size = -1
    while size != len(Q) + len(N):
        size = len(Q) + len(N)
        for s in list(Q):
            b = add(p, rt(s))
            for u in list(N): Q.add(add(b, u))
        N |= Q
    bad = [s for s in Q if om(add(p, rt(s))) != p]
    print("class", h, "| types of the interval along the way", ch, "| at the end", p, "| N", len(N), "Q", len(Q), "bad", len(bad), "| u.p = p fails for", sum(add(u, p) != p for u in N), flush=True)
    X = M
if alone:
    from decide import Dec
    print("decide.py: types of M(a), at its changes", [e[1] for e in Dec(n).ev])
