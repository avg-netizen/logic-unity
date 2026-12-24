#!/usr/bin/env python3
"""text.py: sections 2 to 5 of finite-paper/PROOF.md, programmed from the text of that file, clause by clause (parser included).
python3 text.py old  -> compares with the library's answers in audit-mixed/scratch/Sec2.log and audit-finite-1/scratch/Extra.log (250 sources)
python3 text.py gen  -> second part of Names.lean: the library's parser on printed tapes and on damaged tapes;  ./chk.sh Names;  python3 text.py cmp -> compares
python3 text.py laws -> tests the main statements of sections 8 to 14 on the sources"""
import sys, re, os, random, functools
sys.setrecursionlimit(1000000)
S = os.path.dirname(os.path.abspath(__file__)) + '/'
A0 = S + '../../'
memo = functools.lru_cache(None)
# 2.1 notations: 0 is None, omega^e*n + r is (e,n,r)
@memo
def ncmp(a, b):
    if a is None or b is None: return (a is not None) - (b is not None)
    return ncmp(a[0], b[0]) or (a[1] > b[1]) - (a[1] < b[1]) or ncmp(a[2], b[2])
def ins(e, n, x):
    if x is None: return (e, n, None)
    c = ncmp(e, x[0])
    return x if c < 0 else (e, n + x[1], x[2]) if c == 0 else (e, n, x)
def add(a, b): return b if a is None else ins(a[0], a[1], add(a[2], b))
def mul(a, f): return None if a is None else a if f is None else (add(a[0], f), 1, None)
ONE = (None, 1, None)
# 2.2 expressions: 's' or (n,p,q,c); a sum is a tuple of (o,e), o = None or an expression
def hd(c): return 's' if not c or c[0][0] is None else c[0][0]
# 2.3 the comparator
def tcmp(s, t):
    (o, e), (o1, f) = s, t
    if o is None or o1 is None: return ncmp(e, f) if o is None and o1 is None else -1 if o is None else 1
    return cmp(o, o1) or ncmp(e, f)
def scmp(c, d):
    if not c or not d: return bool(c) - bool(d)
    return tcmp(c[0], d[0]) or scmp(c[1:], d[1:])
def s3(u, x):
    c = u[3]
    if not c or c[0][0] is None: return -1
    r = cmp(c[0][0], x)
    return r if r else 0 if c == ((c[0][0], None),) else 1
def s2(u, x):
    r = cmp(u[2], x)
    return 1 if r > 0 else s3(u, x) if r < 0 else 0 if not u[3] else 1
def s1(u, x): return s2(u, x) if cmp(u[1], x) < 0 else 1
@memo
def cmp(u, v):
    if u == 's' or v == 's': return (u != 's') - (v != 's')
    if u[0] < v[0]: return s1(u, v)
    if u[0] > v[0]: return -s1(v, u)
    r = cmp(u[1], v[1])
    if r: return s2(u, v) if r < 0 else -s2(v, u)
    r = cmp(u[2], v[2])
    if r: return s3(u, v) if r < 0 else -s3(v, u)
    return scmp(u[3], v[3])
# 2.4
def oplus(x, y):
    if not y: return x
    if not x or tcmp(x[0], y[0]) < 0: return y
    return (x[0],) + oplus(x[1:], y)
def odot(x, f): return () if not x else x if f is None else ((x[0][0], add(x[0][1], f)),)
# 3.1 scripts: None, ('say',p), ('seq',s,t), ('loop',s,a)
def base(s): return set() if s is None else {s[1]} if s[0] == 'say' else base(s[1]) | base(s[2]) if s[0] == 'seq' else base(s[1])
def live(s): return bool(base(s))
def cnf(s): return None if s is None else ONE if s[0] == 'say' else (add if s[0] == 'seq' else mul)(cnf(s[1]), cnf(s[2]))
def sel(keep, s):
    if s is None: return None
    if s[0] == 'say': return s if keep(s[1]) else None
    return ('seq', sel(keep, s[1]), sel(keep, s[2])) if s[0] == 'seq' else ('loop', sel(keep, s[1]), s[2])
def process(i, x, t):
    if t is None: return x
    if t[0] == 'say': return ('loop', x, ('say', 0)) if t[1] == i else ('seq', x, t)
    if t[0] == 'seq': return process(i, process(i, x, t[1]), t[2])
    s, a = t[1:]
    if not live(a): return process(i, x, s)
    b, c = sel(lambda p: p == i, s), sel(lambda p: p != i, s)
    return ('loop', ('seq', x, c), ('loop', b, a)) if live(b) else ('seq', x, ('loop', c, a))
def read(d, w): return None if not w else process(d, ('say', w[0]), read(d + 1, w[1:]))
# 3.2 sources: 's', ('r',t), ('m',p,q,K,w)
def legal(p): return p == 's' or (legal(p[1]) if p[0] == 'r' else legal(p[1]) and legal(p[2]) and all(map(legal, p[3])) and all(x < len(p[3]) + k for k, x in enumerate(p[4])))
# 3.3
def ssum(E, s):
    if s is None: return ()
    if s[0] == 'say': return ((E[s[1]] if s[1] < len(E) else None, None),)
    return oplus(ssum(E, s[1]), ssum(E, s[2])) if s[0] == 'seq' else odot(ssum(E, s[1]), cnf(s[2]))
@memo
def at(p, n):
    if p == 's': return 's'
    if p[0] == 'r': return at(p[1], n + 1)
    return (n, at(p[1], n), at(p[2], n), ssum([at(k, n) for k in p[3]], read(len(p[3]), p[4])))
# 3.4, 1.4 trees: ('a',i), ('b',j,x,y,z)
a = [('a', i) for i in range(4)]
def Atree(X, s):
    if s is None: return a[0]
    if s[0] == 'say': return X[s[1]] if s[1] < len(X) else a[1]
    if s[0] == 'seq': return ('b', 0, Atree(X, s[1]), Atree(X, s[2]), a[0])
    return ('b', 1, Atree(X, s[1]), Atree([], s[2]), a[0]) if live(s[1]) else a[0]
@memo
def sh(p):
    if p == 's': return a[2]
    if p[0] == 'r': return ('b', 3, a[0], a[0], sh(p[1]))
    return ('b', 2, sh(p[1]), sh(p[2]), Atree([sh(k) for k in p[3]], read(len(p[3]), p[4])))
@memo
def emb(s, t):
    if t[0] == 'a': return s == t
    return any(emb(s, x) for x in t[2:]) or s[0] == 'b' and s[1] == t[1] and all(emb(x, y) for x, y in zip(s[2:], t[2:]))
# 4.1
def tidys(c): return tuple((None if o is None else tidy(o), e) for o, e in c)
@memo
def tidy(u):
    if u == 's': return u
    w = (u[0], tidy(u[1]), tidy(u[2]), tidys(u[3]))
    return w[2] if cmp(w, w[2]) == 0 else hd(w[3]) if cmp(w, hd(w[3])) == 0 else w
# 4.2 words are tuples
def join(d, w, z): return w + tuple(p + len(w) if p >= d else p for p in z)
def tg(d, w): return tuple(d if p < 3 else d + 1 + (p - 3) for p in w)
def pw(f):
    if f is None: return ()
    v, r = (0,) + tg(3, pw(f[0])), ()
    for _ in range(f[1]): r = join(3, r, v)
    return join(3, r, pw(f[2]))
def digits(d, i, s): return () if not s else join(d, (i,) + tg(d, pw(s[0][1])), digits(d, i + 1, s[1:]))
# 4.3
def real(i, u):
    if u == 's': return 's'
    j, x, y, s = u
    r = ('m', real(j, x), real(j, y), tuple('s' if o is None else real(j, o) for o, _ in s), digits(len(s), 0, s))
    for _ in range(max(j - i, 0)): r = ('r', r)
    return r
@memo
def canon(p): return real(0, tidy(at(p, 0)))
# 5.1 tapes are tuples of rows (xs, m)
def monus(x, y): return max(x - y, 0)
def act(f, V): return tuple((tuple(map(f, xs)), m) for xs, m in V)
def up(o, W, V): return act(lambda x: x if x < o else x + W, V)
def dn(o, W, V): return act(lambda x: x if x < o else monus(x, W), V)
def rel(c, n, V): return act(lambda x: x if x < 3 else 3 + min(c, n) if x == 3 else x + n, V)
def unr(n, V): return act(lambda x: x if x < 3 else 3 if x < 4 + n else monus(x, n), V)
def slot(U): return len(U) + 4
# 5.2
def node(j, k): return ((0, 1, 2, j, k, k + 1), 3)
STEM = (((0, 1, 2), 1), ((0, 1, 2, 3), 1), ((0, 1, 2, 3, 4), 2))
F = (((0, 1, 2, 3, 4, 5), 3), ((3, 4, 5, 6), 1), ((3, 4, 5, 6, 7), 2), ((5, 6, 7, 8), 1), ((0, 1, 2, 6, 8, 9), 3))
def Bl(P, j, k): return (((3, 4, j, k, k + 1), 2), node(j, k + 1), ((3, 4, j, k, k + 2, k + 3), 3), node(j, k + 3)) + rel(monus(k, 1), k, P)
def dbl(V, A, j): return A + rel(monus(j, 3), monus(j, 4) + len(A), V)
@memo
def T(k, j):
    if k == 0: return up(5, monus(j, 5), (((3, 4, 5, 6), 1), node(5, 6)))
    A = T(k - 1, j); g = j + len(A)
    return A + Bl((), j, g) + (((3, 4, j, g + 2, g + 4, g + 5), 3), node(j, g + 5))
def Lr(k, P, Q, j):
    j1 = j + len(T(k, j))
    return T(k, j) + dbl(Q, Bl(P, j, j1), j1)
# 5.3
@memo
def R(k, p):
    if p == 's': return F
    if p[0] == 'r': return R(k + 1, p[1])
    d, w = len(p[3]), p[4]
    P, Q = R(k, p[1]), R(k, p[2]); U = P + Lr(k, P, Q, slot(P)); o = slot(U); L = Lr(k, P, Q, o)
    xs, out = [], ()
    for i in w:
        W = sum(xs)
        blk = up(o, W, dbl(R(k, p[3][i]), L, o)) if i < d else (node(o + sum(xs[:i - d]), o + W),)
        xs.append(len(blk)); out += blk
    return U + out
def prt(p): return STEM + R(0, canon(p))
# 5.4 undefined = None
def parse(U): return D(monus(len(U) - 3, 20), 0, U[3:]) if U[:3] == STEM else None
@memo
def D(m, k, P):
    if P == F: return 's'
    if m == 0 or P[:5] != F or len(P) < len(T(k, 5)) + 19: return None
    r = M(m - 1, k, P)
    if r is not None: return r
    t = D(m - 1, k + 1, P)
    return None if t is None else ('r', t)
def M(m1, k, P):
    for i in range(len(P)):
        P1 = P[:i]; j = slot(P1); j1 = j + len(T(k, j)); B = Bl(P1, j, j1); H = P1 + T(k, j) + B; de = monus(j1, 4) + len(B)
        if P[:len(H)] != H: continue
        p = D(m1, k, P1)
        if p is None: continue
        Z = P[len(H):]
        for n in range(len(Z) + 1):
            Y = Z[:n]; Y1 = unr(de, Y)
            if rel(monus(j1, 3), de, Y1) != Y: continue
            q = D(m1, k, Y1)
            if q is None: continue
            ev = stream(m1, k, p, q, Z[n:])
            if ev is not None: return pack(p, q, ev)
    return None
def stream(m1, k, p, q, V0):
    Ps, Qs = R(k, p), R(k, q); o = slot(Ps + Lr(k, Ps, Qs, slot(Ps))); L = Lr(k, Ps, Qs, o); lam = len(L)
    def St(xs, V):
        if not V: return ()
        W = sum(xs)
        def choices():
            for l in range(len(xs)):
                if V[0] == node(o + sum(xs[:l]), o + W): yield ('link', l), 1
            if V[:lam] == up(o, W, L):
                for n in range(monus(len(V), lam) + 1):
                    Y = V[lam:lam + n]; Y1 = unr(monus(o, 4) + lam, dn(o, W, Y))
                    if up(o, W, rel(monus(o, 3), monus(o, 4) + lam, Y1)) == Y:
                        e = D(m1, k, Y1)
                        if e is not None: yield ('kid', e), lam + n
        for e, c in choices():
            r = St(xs + (c,), V[c:])
            if r is not None: return (e,) + r
        return None
    return St((), V0)
def pack(p, q, ev):
    d = len(ev)
    return ('m', p, q, tuple(e if t == 'kid' else 's' for t, e in ev), tuple(i if t == 'kid' else d + e for i, (t, e) in enumerate(ev)))
# 5.5
def code(U): r = parse(U); return r is not None and prt(r) == U

# ---- comparison
def tp(V): return ' '.join('.'.join(map(str, r)) + '/' + str(m) for r, m in V)
def H(s): return sum((i + 1) * ord(c) for i, c in enumerate(s)) % 1000003
def show(p): return 's' if p == 's' else 'r' + show(p[1]) if p[0] == 'r' else '(' + show(p[1]) + show(p[2]) + '[' + ''.join(map(show, p[3])) + ']' + '.'.join(map(str, p[4])) + ')'
def from_lean(path):
    """the sources, read from the lists l0, l10, ... of a Lean file written by the earlier scripts"""
    t = open(path).read(); out = []
    for body in re.findall(r'^def l\d+ : List Mixed := \[(.*)\]$', t, re.M):
        tok = re.findall(r'\.seed|\.raise|mv|\d+|[()\[\],]', body); pos = 0
        def src():
            nonlocal pos
            x = tok[pos]; pos += 1
            if x == '.seed': return 's'
            assert x == '(', x
            x = tok[pos]; pos += 1
            if x == '.raise': r = ('r', src())
            else: r = ('m', src(), src(), lst(src), lst(num))
            assert tok[pos] == ')'; pos += 1
            return r
        def num():
            nonlocal pos
            pos += 1; return int(tok[pos - 1])
        def lst(f):
            nonlocal pos
            assert tok[pos] == '['; pos += 1; r = []
            while tok[pos] != ']':
                if tok[pos] == ',': pos += 1
                r.append(f())
            pos += 1; return tuple(r)
        while pos < len(tok):
            if tok[pos] == ',': pos += 1
            out.append(src())
    return out
SEC, EXT = A0 + 'audit-mixed/scratch/Sec2', A0 + 'audit-finite-1/scratch/Extra'
def damaged(ps):
    """printed tapes, tapes of sources that are not canonical, and tapes with one change"""
    r = random.Random(3); out = []
    for p in ps:
        out.append(prt(p)); out.append(STEM + R(0, p))
    for U in list(out):
        for _ in range(3):
            V = list(U); c = r.randrange(6)
            if c == 0: V = V[:r.randrange(len(V))]
            elif c == 1: del V[r.randrange(len(V))]
            elif c == 2: i = r.randrange(len(V)); V.insert(i, V[i])
            elif c == 3: V.append(r.choice(V[3:] or V))
            else:
                i = r.randrange(max(len(V) - 12, 0) if c == 4 else 0, len(V)); xs, m = V[i]; xs = list(xs); xs[r.randrange(len(xs))] += r.choice([-1, 1]); xs = [max(x, 0) for x in xs]; V[i] = (tuple(xs), m)
            out.append(tuple(V))
    # links changed: the last row points to another place; such tapes are often still recognized
    for U in list(out[:2 * len(ps)]):
        xs, m = U[-1]
        if len(xs) == 6 and xs[:3] == (0, 1, 2):
            for V in out[:2 * len(ps)]:
                if len(V) == len(U): continue
                out.append(U + (((0, 1, 2, xs[3], xs[5], xs[5] + 1), 3),)); out.append(U + (((0, 1, 2, xs[3], len(U) + 1, len(U) + 2), 3),)); break
    return [U for U in dict.fromkeys(out) if U]
def psrc():
    A = [p for p in from_lean(SEC + '.lean') + from_lean(EXT + '.lean') if len(prt(p)) <= 75 and len(R(0, p)) <= 75]
    return A[:60]
if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'old':
        for f, kind in ((SEC, 'sec'), (EXT, 'ext')):
            A = from_lean(f + '.lean'); X = [at(p, 0) for p in A]; sg = '<=>'
            P = ['cmp ' + ''.join(sg[cmp(u, v) + 1] for u in X for v in X)]
            if kind == 'sec':
                P.append('emb ' + ''.join('01'[emb(sh(p), sh(q))] for p in A for q in A))
                P += [f'tape {i} {len(U)} {H(tp(U))} {len(prt(p))} {H(tp(prt(p)))}' for i, p in enumerate(A) for U in [STEM + R(0, p)]]
            else:
                P.append('tidy ' + ''.join(sg[cmp(tidy(u), v) + 1] + '01'[tidy(u) == u] for u in X for v in X))
                P += [f'tape {i} {len(prt(p))} {H(tp(prt(p)))}' for i, p in enumerate(A)]
            L = [l for l in open(f + '.log').read().split('\n') if re.match('cmp |emb |tidy |tape ', l)]
            print(os.path.basename(f), 'sources', len(A), 'lines', len(L), len(P), 'differences', sum(x != y for x, y in zip(L, P)))
    if mode in ('gen', 'cmp'):
        T0 = damaged(psrc())
    if mode == 'gen':
        t = '''/-! The library's parser on printed and on damaged tapes (written by `text.py`; the tapes are in `tapes.txt`). -/
section
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Product
namespace TextCheck
def rd (s : String) : Pat := (s.splitOn " ").filterMap fun r => match r.splitOn "/" with
  | [a, m] => some (((a.splitOn ".").filterMap String.toNat?), m.toNat!)
  | _ => none
def shw : Mixed → String
  | .seed => "s"
  | .raise t => "r" ++ shw t
  | .move p q d ks w => "(" ++ shw p ++ shw q ++ "[" ++ String.join (List.ofFn fun i : Fin d => shw (ks i)) ++ "]" ++ ".".intercalate (w.map toString) ++ ")"
#eval show IO Unit from do
  let s ← IO.FS.readFile "/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/finite-paper/scratch/tapes.txt"
  let mut i := 0
  for l in s.splitOn "\\n" do
    if l ≠ "" then
      let V := rd l
      let c := if decide (Mixed.Normal.standard (epsStep 5) V) then "1" else "0"
      IO.println s!"parse {i} {match Mixed.Parse.decode (epsStep 5) V with | none => "-" | some p => shw p} {c}"
      i := i + 1
end TextCheck
end
'''
        n = open(S + 'Names.lean').read().split('/-! The library')[0]; open(S + 'Names.lean', 'w').write(n + t); open(S + 'tapes.txt', 'w').write('\n'.join(map(tp, T0)) + '\n'); print('tapes', len(T0), 'longest', max(map(len, T0)))
    if mode == 'cmp':
        L = [l for l in open(S + 'Names.log').read().split('\n') if l.startswith('parse ')]
        P = [f"parse {i} {'-' if q is None else show(q)} {int(code(U))}" for i, U in enumerate(T0) for q in [parse(U)]]
        print('tapes', len(T0), 'lines', len(L), len(P), 'differences', sum(x != y for x, y in zip(L, P)), '; recognized', sum(' - ' not in l for l in P), 'canonical', sum(l.endswith(' 1') for l in P))
    if mode == 'laws':
        A = from_lean(SEC + '.lean') + from_lean(EXT + '.lean'); X = [at(p, 0) for p in A]
        print('sources', len(A), 'legal', sum(map(legal, A)))
        print('13.3 canon(p)<0> = tidy(p<0>): failures', sum(at(canon(p), 0) != tidy(u) for p, u in zip(A, X)), '; changed by tidy', sum(tidy(u) != u for u in X))
        print('14.1 canon(p)<0> = p<0> up to order: failures', sum(cmp(at(canon(p), 0), u) != 0 for p, u in zip(A, X)))
        print('10.8 embedding but larger:', sum(emb(sh(p), sh(q)) and cmp(u, v) > 0 for p, u in zip(A, X) for q, v in zip(A, X)), 'embeddings', sum(emb(sh(p), sh(q)) for p in A for q in A))
        print('12.3 equivalent but tidy forms differ:', sum(cmp(u, v) == 0 and tidy(u) != tidy(v) for u in X for v in X), '; equivalent pairs of different sources', sum(cmp(X[i], X[j]) == 0 for i in range(len(A)) for j in range(i)))
        B = [p for p in A if len(prt(p)) <= 90]
        print('print(p) is a canonical code: failures', sum(not code(prt(p)) for p in B), '; canon(parse(print p)) = canon(p): failures', sum(canon(parse(prt(p))) != canon(p) for p in B), 'of', len(B))
