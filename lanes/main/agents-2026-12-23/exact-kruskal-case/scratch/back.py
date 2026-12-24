# The other direction: canonical codes read back as terms over c, g, f and a commutative h.
# (1) reading b0 as commutative; (2) contexts H(x,y) over c,g,f,h for an ORDERED pair x >= y: for each context a false pair is built as in NOTE.md.
import sys, itertools
sys.argv = ['comm.py', '1']
from comm import *
# canonical sums as trees: which pairs of canonical codes are embedded with b0 commutative, but not covered
@memo
def ec(s, t):
    if t[0] == 'a': return s == t
    if any(ec(s, x) for x in t[2:]): return True
    if s[0] != 'b' or s[1] != t[1]: return False
    return all(ec(x, y) for x, y in zip(s[2:], t[2:])) or (s[1] == 0 and ec(s[2], t[3]) and ec(s[3], t[2]))
A = [t for n in range(1, 7) for t in allt(n)]
L = sorted(((len(prt(G(s))) + len(prt(G(t))), len(prt(G(s))), len(prt(G(t))), s, t) for s in A for t in A if ec(T(s), T(t)) and not emb(T(s), T(t))), key=lambda m: (m[:3], repr(m)))
print('(1) commutative reading, embedded but not covered:', len(L), 'fewest rows', L[0] if L else None)
# (2) contexts H over 'x','y': every h(x,y) is replaced by H[x,y]; c, g, f stay. NOTE.md, section 4: a false pair for every H.
def vs(H): return {H} & {'x', 'y'} if isinstance(H, str) else set().union(*(vs(a) for a in H[1:]))
def sub(H, x, y): return x if H == 'x' else y if H == 'y' else H if H == 'c' else (H[0],) + tuple(sub(a, x, y) for a in H[1:])
C = {}
def code(H, t):
    if (H, t) not in C: C[H, t] = 'c' if t == 'c' else sub(H, code(H, t[1]), code(H, t[2])) if t[0] == 'h' else (t[0],) + tuple(code(H, a) for a in t[1:])
    return C[H, t]
def gs(n): return 'c' if n == 0 else ('g', gs(n - 1))
gd = memo(lambda t: 0 if t == 'c' else (t[0] == 'g') + max(map(gd, ch(t))))           # depth of g
def hide(A, x, y):                       # a term r without h(x,y), all its h sorted, such that A[x,y] is embedded in the code of r
    if A == 'x': return x
    if A == 'y': return y
    if A == 'c': return 'c'
    r = [hide(a, x, y) for a in A[1:]]
    if A[0] in 'gf': return (A[0],) + tuple(r)
    V, W_ = vs(A[1]), vs(A[2])
    if not V | W_: return ('h', 'c', 'c')
    if V and W_ and not V & W_:          # {x} and {y}: exchanged
        p, q = r if 'x' in V else r[::-1]
        return ('h', ('f', q, gs(gd(p) + 1), 'c'), p)
    a = ('f', r[0], r[1], 'c'); K = V & W_ or V | W_
    return ('h', a, 'c') if 'x' in K else ('h', gs(gd(a) + 1), a)
@memo
def srtd(t): return t == 'c' or all(map(srtd, ch(t))) and (t[0] != 'h' or cmpE(ev(G(t[1]), 0), ev(G(t[2]), 0)) >= 0)
def ctx(n):
    if n == 1: return ['c', 'x', 'y']
    return [('g', a) for a in ctx(n - 1)] + [('h', a, b) for i in range(1, n - 1) for a in ctx(i) for b in ctx(n - 1 - i) if (i, repr(a)) <= (n - 1 - i, repr(b))] + \
        [('f', a, b, d) for i in range(1, n) for j in range(1, n - 1 - i) for a in ctx(i) for b in ctx(j) for d in ctx(n - 1 - i - j)]
L_ = ('f', 'x', 'y', 'c'); P1 = ('h', L_, 'y'); P2 = ('h', L_, 'x')
def parts(H): return [H] + ([] if isinstance(H, str) else [p for a in H[1:] for p in parts(a)])
named = [P1, P2, ('h', P2, P1), ('f', P2, P1, 'c'), ('h', ('f', 'x', P2, 'c'), P2), ('h', ('g', 'x'), 'y'), ('h', ('f', P2, P1, 'c'), ('f', P1, P2, 'c'))]
Hs = named + [H for n in range(1, 8) for H in ctx(n)]; ok = 0
for H in Hs:
    y = gs(1); x = ('f', gs(1 + max([1] + [gd(hide(A, 'c', y)) for A in parts(H) if 'x' not in vs(A)])), 'c', 'c'); u, v = ('h', x, y), hide(H, x, y)
    good = srtd(u) and srtd(v) and le(code(H, u), code(H, v)) and not le(u, v, False) and not emb(T(u), T(v)); ok += good
    if not good: print('NO', H, srtd(u), srtd(v), le(code(H, u), code(H, v)), le(u, v, False))
print('(2) contexts', len(Hs), 'with a false pair built as in the note', ok)
