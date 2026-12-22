"""Second part of the port: tidy/collapse/realize/canonical (PointerCoverNormal*), shapes and the
structural covering Four.Emb (PointerCoverFour, PointerCoverMixed, PointerCoverWeighted, Promotion.plug)."""
from functools import lru_cache
import port as P
from port import LT, EQ, GT
SEED = ('seed',)

def leading(s): return s[0][0] if s and s[0][0] is not None else 'S'
def collapse(i, a, b, s):
    w = ('M', i, a, b, s)
    if P.cmpE(w, b) == EQ: return b
    l = leading(s)
    if P.cmpE(w, l) == EQ: return l
    return w
@lru_cache(maxsize=None)
def tidy(u):
    if u == 'S': return 'S'
    _, i, a, b, s = u
    return collapse(i, tidy(a), tidy(b), tuple((None if o is None else tidy(o), f) for (o, f) in s))

def raises(p, n):
    for _ in range(n): p = ('raise', p)
    return p
def sh(a, d, x): return x if x < a else x + d
def plus(d, w, z): return w + tuple(sh(d, len(w), x) for x in z)
def join(w, z): return w + tuple(sh(3, len(w), x) for x in z)
def high(d, i): return 3 if i == 0 else d + max(i - 3, 0)
def rise(d, w): return tuple(high(d, i) for i in w)
def copies(w, n):
    out = ()
    for _ in range(n): out = join(out, w)
    return out
def powerWord(a):
    if not a: return ()
    (e, k), rest = a[0], a[1:]
    return join(copies((0,) + rise(4, powerWord(e)), k), powerWord(rest))
def target(d, p): return d if p < 3 else d + 1 + (p - 3)
def term(d, i, w): return (i,) + tuple(target(d, p) for p in w)
def digit(d, i, f): return term(d, i, powerWord(f))
def digits(d, i, s):
    if not s: return ()
    return plus(d, digit(d, i, s[0][1]), digits(d, i + 1, s[1:]))
def realize(i, u):
    if u == 'S': return SEED
    _, j, a, b, s = u
    d = len(s)
    m = ('move', realize(j, a), realize(j, b), d,
         tuple(SEED if s[k][0] is None else realize(j, s[k][0]) for k in range(d)), digits(d, 0, s))
    return raises(m, max(j - i, 0))
def form(p): return tidy(P.toExpr(0, p))
def canonical(p): return realize(0, form(p))

# ---- shapes: Four = ('a', i) | ('b', j, x, y, z)
A0, A1, A2 = ('a', 0), ('a', 1), ('a', 2)
def _pe(a, m, s):
    t = s[0]
    if t == 'nil': return A0
    if t == 'say':
        i, x = m(s[1])
        return A0 if i == 0 else A1 if i == 1 else x
    if t == 'seq': return ('b', 0, _pe(a, m, s[1]), _pe(a, m, s[2]), A0)
    if P.live(s[1]): return ('b', 1, _pe(a, m, s[1]), _pe(a, lambda _: (1, a), s[2]), A0)
    return A0
@lru_cache(maxsize=None)
def shape(t):
    if t[0] == 'seed': return A2
    if t[0] == 'raise': return ('b', 3, A0, A0, shape(t[1]))
    _, p, q, d, kids, w = t
    ks = [shape(k) for k in kids]
    eta = lambda i: ks[i] if i < d else A0
    sym = lambda x: (2, eta(x)) if x < d else (1, eta(0))
    return ('b', 2, shape(p), shape(q), _pe(eta(0), sym, P.read(d, w)))
@lru_cache(maxsize=1 << 21)
def emb(s, t):
    if t[0] == 'a': return s == t
    if s[0] == 'b' and s[1] == t[1] and emb(s[2], t[2]) and emb(s[3], t[3]) and emb(s[4], t[4]): return True
    return emb(s, t[2]) or emb(s, t[3]) or emb(s, t[4])
def cover(p, q): return emb(shape(p), shape(q))
def mcmp(p, q): return P.cmpE(P.toExpr(0, p), P.toExpr(0, q))
