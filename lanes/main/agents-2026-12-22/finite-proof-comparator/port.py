"""Port of the executable comparator of PointerCoverExactCompare (A-R2285) to Python.

Expr  : 'S'  |  ('M', n, p, q, c)      c : tuple of (o, e), o = None | Expr, e = ordinal < eps0
ordinal < eps0 (NONote): tuple of (exp, coeff), exps strictly decreasing, coeff >= 1; () is 0.
Script: ('nil',) | ('say', p) | ('seq', s, t) | ('loop', s, a)
Mixed : ('seed',) | ('raise', t) | ('move', p, q, d, kids(tuple of length d), word(tuple))

Functions mirror the Lean definitions by name.  LT/EQ/GT = -1/0/1.
"""
import sys
from functools import lru_cache
sys.setrecursionlimit(100000)
LT, EQ, GT = -1, 0, 1

# ---------- ordinals below eps0 (ONote in normal form) ----------
@lru_cache(maxsize=None)
def ocmp(a, b):
    for (e1, n1), (e2, n2) in zip(a, b):
        c = ocmp(e1, e2)
        if c: return c
        if n1 != n2: return LT if n1 < n2 else GT
    return (len(a) > len(b)) - (len(a) < len(b))

def oadd(a, b):
    if not b: return a
    e2, n2 = b[0]
    out = []
    for (e1, n1) in a:
        c = ocmp(e1, e2)
        if c == GT: out.append((e1, n1))
        elif c == EQ: return tuple(out) + ((e1, n1 + n2),) + b[1:]
        else: break
    return tuple(out) + b

O0 = ()
O1 = ((O0, 1),)
def opow(a): return ((a, 1),)            # omega ^ a
def omul_pow(x, a):                      # x * omega ^ a   (NONote mul by `pow a`)
    if not a: return x                   # omega^0 = 1
    if not x: return O0
    return ((oadd(x[0][0], a), 1),)

def cmpNONote(a, b): return ocmp(a, b)

# ---------- Script ----------
NIL = ('nil',)
def live(s):
    t = s[0]
    if t == 'nil': return False
    if t == 'say': return True
    if t == 'seq': return live(s[1]) or live(s[2])
    return live(s[1])

def select(i, b, s):
    t = s[0]
    if t == 'nil': return NIL
    if t == 'say': return s if ((s[1] == i) == b) else NIL
    if t == 'seq': return ('seq', select(i, b, s[1]), select(i, b, s[2]))
    return ('loop', select(i, b, s[1]), s[2])

def process(i, x, s):
    t = s[0]
    if t == 'nil': return x
    if t == 'say': return ('loop', x, ('say', 0)) if s[1] == i else ('seq', x, s)
    if t == 'seq': return process(i, process(i, x, s[1]), s[2])
    a = s[2]
    if live(a):
        b = select(i, True, s[1]); c = select(i, False, s[1])
        if live(b): return ('loop', ('seq', x, c), ('loop', b, a))
        return ('seq', x, ('loop', c, a))
    return process(i, x, s[1])

def read(i, w):
    if not w: return NIL
    return process(i, ('say', w[0]), read(i + 1, w[1:]))

def cnf(s):
    t = s[0]
    if t == 'nil': return O0
    if t == 'say': return O1
    if t == 'seq': return oadd(cnf(s[1]), cnf(s[2]))
    return omul_pow(cnf(s[1]), cnf(s[2]))

# ---------- Expr weight ----------
@lru_cache(maxsize=None)
def wt(u):
    if u == 'S': return 1
    return 1 + wt(u[2]) + wt(u[3]) + cnfWt(u[4])
def cnfWt(c):
    return sum(1 if o is None else 1 + wt(o) for (o, e) in c)

# ---------- comparator, literal fuelled version (reference) ----------
def cnfIsNilOrd(c): return EQ if not c else GT

def cmpExprFuel(k, u, v):
    if k == 0: return EQ
    k -= 1
    if u == 'S': return EQ if v == 'S' else LT
    if v == 'S': return GT
    _, n1, p1, q1, c1 = u
    _, n2, p2, q2, c2 = v
    def left():
        r = cmpExprFuel(k, q1, v)
        if r == GT: return GT
        if r == EQ: return cnfIsNilOrd(c1)
        return cmpCnfExprFuel(k, c1, v)
    def right():
        r = cmpExprFuel(k, q2, u)
        if r == GT: return GT
        if r == EQ: return cnfIsNilOrd(c2)
        return cmpCnfExprFuel(k, c2, u)
    if n1 < n2:
        return left() if cmpExprFuel(k, p1, v) == LT else GT
    if n2 < n1:
        return -(right() if cmpExprFuel(k, p2, u) == LT else GT)
    r = cmpExprFuel(k, p1, p2)
    if r == LT: return left()
    if r == GT: return -right()
    r = cmpExprFuel(k, q1, q2)
    if r == LT: return cmpCnfExprFuel(k, c1, v)
    if r == GT: return -cmpCnfExprFuel(k, c2, u)
    return cmpCnfFuel(k, c1, c2)

def cmpCnfExprFuel(k, c, v):
    if k == 0: return EQ
    k -= 1
    if not c: return LT
    (a, e) = c[0]
    if a is None: return LT
    r = cmpExprFuel(k, a, v)
    if r != EQ: return r
    if ocmp(O0, e) == LT: return GT
    return EQ if len(c) == 1 else GT

def cmpHeadFuel(k, o1, e1, o2, e2):
    if o1 is None: return cmpNONote(e1, e2) if o2 is None else LT
    if o2 is None: return GT
    r = cmpExprFuel(k, o1, o2)
    return cmpNONote(e1, e2) if r == EQ else r

def cmpCnfFuel(k, c1, c2):
    if k == 0: return EQ
    k -= 1
    if not c1: return EQ if not c2 else LT
    if not c2: return GT
    r = cmpHeadFuel(k, c1[0][0], c1[0][1], c2[0][0], c2[0][1])
    return cmpCnfFuel(k, c1[1:], c2[1:]) if r == EQ else r

def cmpExprRef(u, v): return cmpExprFuel(wt(u) + wt(v) + 1, u, v)

# ---------- comparator without fuel, memoized (used for enumeration) ----------
@lru_cache(maxsize=1 << 21)
def cmpE(u, v):
    if u == 'S': return EQ if v == 'S' else LT
    if v == 'S': return GT
    _, n1, p1, q1, c1 = u
    _, n2, p2, q2, c2 = v
    if n1 < n2:
        return _left(q1, c1, v) if cmpE(p1, v) == LT else GT
    if n2 < n1:
        return -(_left(q2, c2, u) if cmpE(p2, u) == LT else GT)
    r = cmpE(p1, p2)
    if r == LT: return _left(q1, c1, v)
    if r == GT: return -_left(q2, c2, u)
    r = cmpE(q1, q2)
    if r == LT: return cmpCE(c1, v)
    if r == GT: return -cmpCE(c2, u)
    return cmpC(c1, c2)

def _left(q1, c1, v):
    r = cmpE(q1, v)
    if r == GT: return GT
    if r == EQ: return cnfIsNilOrd(c1)
    return cmpCE(c1, v)

def cmpCE(c, v):
    if not c: return LT
    (a, e) = c[0]
    if a is None: return LT
    r = cmpE(a, v)
    if r != EQ: return r
    if e != O0: return GT
    return EQ if len(c) == 1 else GT

def cmpOptExp(o1, e1, o2, e2):
    if o1 is None: return cmpNONote(e1, e2) if o2 is None else LT
    if o2 is None: return GT
    r = cmpE(o1, o2)
    return cmpNONote(e1, e2) if r == EQ else r

def cmpC(c1, c2):
    for (o1, e1), (o2, e2) in zip(c1, c2):
        r = cmpOptExp(o1, e1, o2, e2)
        if r != EQ: return r
    return (len(c1) > len(c2)) - (len(c1) < len(c2))

# ---------- cnf arithmetic, scriptToCnf, toExpr ----------
def cnfAddOnto(o2, e2, ys, xs):
    out = []
    for (o1, e1) in xs:
        if cmpOptExp(o1, e1, o2, e2) == LT: break
        out.append((o1, e1))
    return tuple(out) + ys

def cnfAdd(xs, ys):
    if not ys: return xs
    return cnfAddOnto(ys[0][0], ys[0][1], ys, xs)

def cnfMulPow(xs, f):
    if not xs: return ()
    if f != O0: return ((xs[0][0], oadd(xs[0][1], f)),)
    return xs

def scriptToCnf(d, kids, s):
    t = s[0]
    if t == 'nil': return ()
    if t == 'say': return ((kids[s[1]], O0),) if s[1] < d else ((None, O0),)
    if t == 'seq': return cnfAdd(scriptToCnf(d, kids, s[1]), scriptToCnf(d, kids, s[2]))
    return cnfMulPow(scriptToCnf(d, kids, s[1]), cnf(s[2]))

def toExpr(n, t):
    if t[0] == 'seed': return 'S'
    if t[0] == 'raise': return toExpr(n + 1, t[1])
    _, p, q, d, kids, w = t
    return ('M', n, toExpr(n, p), toExpr(n, q),
            scriptToCnf(d, tuple(toExpr(n, k) for k in kids), read(d, w)))

def scoped(d, w): return all(w[k] < d + k for k in range(len(w)))
def legal(t):
    if t[0] == 'seed': return True
    if t[0] == 'raise': return legal(t[1])
    _, p, q, d, kids, w = t
    return legal(p) and legal(q) and all(legal(k) for k in kids) and scoped(d, w)

# ---------- pretty printers to Lean ----------
def lean_onote(a):
    if not a: return '(0 : NONote)'
    # build from the literals used in tests: sums of omega-powers
    terms = []
    for (e, n) in a:
        t = '(NONote.ofNat 1)' if not e else f'(pow {lean_onote(e)})'
        terms += [t] * n
    return '(' + ' + '.join(terms) + ')'

def lean_expr(u):
    if u == 'S': return 'Expr.seed'
    _, n, p, q, c = u
    cs = ', '.join(f'({"none" if o is None else "some (" + lean_expr(o) + ")"}, {lean_onote(e)})' for (o, e) in c)
    return f'(Expr.move {n} {lean_expr(p)} {lean_expr(q)} [{cs}])'

def lean_mixed(t):
    if t[0] == 'seed': return 'Mixed.seed'
    if t[0] == 'raise': return f'(Mixed.raise {lean_mixed(t[1])})'
    _, p, q, d, kids, w = t
    if d == 0: ks = 'Fin.elim0'
    else: ks = '![' + ', '.join(lean_mixed(k) for k in kids) + ']'
    return f'(Mixed.move {lean_mixed(p)} {lean_mixed(q)} {d} {ks} [{", ".join(map(str, w))}])'

def lean_script(s):
    t = s[0]
    if t == 'nil': return 'Script.nil'
    if t == 'say': return f'(Script.say {s[1]})'
    return f'(Script.{t} {lean_script(s[1])} {lean_script(s[2])})'
ORD = {LT: '.lt', EQ: '.eq', GT: '.gt'}
