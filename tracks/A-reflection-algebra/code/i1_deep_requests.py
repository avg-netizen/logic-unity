"""A-R985 section 3 / G25: the two grammar extensions needed for an exact gain 2.

Part 0.  A Python copy of the DeepItems compiler (Term.word.emit, Tag.row/down, nodeRow),
         the ParamChildBlock relocation (suffix at address 8, renameBase), `block` and
         ParamChildBlockCofinality.tape.  Cross-checked: M^7(compact 2) == block, the
         Lean theorem `ParamChildBlock.opening`.
Part 1.  The literal rows of block and of tape(flatTerm 1, n), classified by the grammar
         reading of A-R985 section 3, with every row that is outside the DeepItems
         grammar flagged.
Part 2.  The proposed moves of the two new constructors, checked against M on literal
         tapes (blp.py).

Evidence only; nothing here is a proof.
"""
from __future__ import annotations
import sys
from blp import M, E, case, copied, is_blp, length, show

# ---------------------------------------------------------------- rows and compiler
Z = (((0, 1, 2), 1), ((0, 1, 2, 3), 1))           # base


def nodeRow(p, j):
    return ((0, 1, 2, j, j + 1), 2) if p == 0 else ((0, 1, 2, p, j, j + 1), 3)


def tag_row(h, e, j):
    p, q, r, s = e
    if h == 'node':
        return nodeRow(p, j)
    if h == 'unit':
        return ((q, p, j, j + 1), 1)
    if h == 'mark':
        return ((r, q, p, j, j + 1), 2)
    if h == 'copy':
        return ((s, r, q, p, j, j + 1), 3)
    raise ValueError(h)


def tag_down(h, e, j):
    p, q, r, s = e
    if h == 'node':
        return (j, p, 0, 0)
    if h == 'unit':
        return (j, p, q, 0)
    return (j, p, q, r)


# Terms: ('nil',) ('node',i,k) ('unit',i,l) ('mark',l,b) ('copy',b,k) ('kf',)
#        new: ('req', b, p_path, k)   -- see Part 2
NIL = ('nil',)


def size(t):
    tag = t[0]
    if tag == 'nil':
        return 0
    if tag == 'kf':
        return 2
    if tag in ('node', 'unit', 'mark', 'copy'):
        return size(t[1]) + 1 + size(t[2])
    raise ValueError(tag)


def emit(t, e, j):
    tag = t[0]
    if tag == 'nil':
        return []
    if tag == 'kf':
        return [tag_row('mark', e, j), tag_row('unit', tag_down('mark', e, j), j + 1)]
    a, b = t[1], t[2]
    out = emit(a, e, j)
    jj = j + size(a)
    out.append(tag_row(tag, e, jj))
    out += emit(b, tag_down(tag, e, jj), jj + 1)
    return out


def node(i, k):
    return ('node', i, k)


def unit(i, l):
    return ('unit', i, l)


def mark(l, b):
    return ('mark', l, b)


def copyh(b, k=NIL):
    return ('copy', b, k)


def bare(d):
    t = NIL
    for _ in range(d):
        t = copyh(t)
    return t


def atUnit(r, i, l):
    return node(r, node(NIL, unit(i, l)))


def flatTerm(d):
    return atUnit(NIL, NIL, mark(NIL, bare(d)))


def mk(rows):
    return (tuple(r for r, _ in rows), tuple(l for _, l in rows))


def unmk(p):
    return list(zip(p[0], p[1]))


def renameBase(x):
    return x + 3 if x < 3 else x


def relabel(rows):
    return [(tuple(renameBase(x) for x in r), l) for r, l in rows]


def sh(a, d, x):
    return x if x < a else x + d


SEED = list(Z) + [((0, 1, 2, 3, 4), 2), ((0, 1, 2, 3, 4, 5), 3), ((3, 4, 5, 6), 1)]


def pairs(j, n):
    out = []
    for k in range(n):
        jj = j + 2 * k
        out += [((3, 4, 5, jj, jj + 1), 2), ((5, jj, jj + 1, jj + 2), 1)]
    return out


def compact(n):
    return SEED + pairs(6, n)


STEM4 = list(Z) + [((0, 1, 2, 3, 4), 2), ((0, 1, 2, 3, 4, 5), 3)]


def suffix(t):
    return emit(t, (0, 0, 0, 0), 8)


def read(t):
    return compact(1) + relabel(suffix(t))


def body(t):
    return [((3, 4, 5, 6), 1)] + pairs(6, 1) + relabel(suffix(t))


def copies(a, B, n):
    out = []
    for k in range(n):
        out += [(tuple(sh(a, len(B) * k, x) for x in r), l) for r, l in B]
    return out


def tape(t, n):
    return STEM4 + copies(5, body(t), n)


BLOCK = read(flatTerm(1)) + [nodeRow(12, 13)]


def mnf(p, cap=10_000):
    k = 0
    while case(p) == 'M':
        p = M(p)
        k += 1
        assert k < cap
    return p, k


def section(title):
    print('\n== ' + title + ' ==')


if __name__ == '__main__':
    section('Part 0: compiler cross-check')
    p = mk(compact(2))
    assert is_blp(p)
    for _ in range(7):
        assert case(p) == 'M'
        p = M(p)
    ok = unmk(p) == BLOCK
    print('M^7(compact 2) == block :', ok)
    assert ok
    print('block:', show(mk(BLOCK)))
    for n in (1, 2):
        T = tape(flatTerm(1), n)
        assert is_blp(mk(T))
        print(f'tape(flatTerm 1,{n}) ({len(T)} rows):', show(mk(T)))
    assert tape(flatTerm(1), 1) == read(flatTerm(1))
    print('tape_one holds literally')


# ================================================================ extended grammar
# Zones are not tracked as types here; the constructors are
#   ('nil',) ('node',i,k) ('unit',i,l) ('mark',l,b) ('copy',b,k) ('kf',)
#   ('req',c,i,k)   NEW (a): a copy request of the unit frame at absolute level c
#                   (c = 0 is the outermost unit), destination = the enclosing row,
#                   children k (an Items list).
# NEW (b): the children k of ('copy',b,k) and of ('req',c,i,k) are Items lists
#   (units allowed), not only nodes.
# Emission carries a stack of unit frames (owner parent, owner index, cut).

def xsize(t):
    tag = t[0]
    if tag == 'nil':
        return 0
    if tag == 'kf':
        return 2
    if tag == 'req':
        return xsize(t[2]) + 1 + xsize(t[3])
    return xsize(t[1]) + 1 + xsize(t[2])


def xemit(t, e, j, st):
    """rows of t at address j, registers e, unit-frame stack st (list of triples)."""
    tag = t[0]
    if tag == 'nil':
        return []
    if tag == 'kf':
        return [tag_row('mark', e, j), tag_row('unit', tag_down('mark', e, j), j + 1)]
    if tag == 'req':
        c, i, k = t[1], t[2], t[3]
        out = xemit(i, e, j, st)
        jj = j + xsize(i)
        S, R, Q = st[c]
        out.append(((S, R, Q, e[0], jj, jj + 1), 3))
        out += xemit(k, (jj, e[0], 0, 0), jj + 1, st)
        return out
    a, b = t[1], t[2]
    out = xemit(a, e, j, st)
    jj = j + xsize(a)
    out.append(tag_row(tag, e, jj))
    d = tag_down(tag, e, jj)
    if tag == 'unit':
        out += xemit(b, d, jj + 1, st + [(e[1], e[0], jj)])
    elif tag in ('node',):
        out += xemit(b, d, jj + 1, st)
    elif tag == 'mark':
        out += xemit(b, d, jj + 1, st)
    elif tag == 'copy':
        out += xemit(b, d, jj + 1, st)
    return out


OWNER34 = (4, 3, 0, 0)                      # cursor registers of the owner (3,4)


def xtape(I):
    return STEM4 + xemit(I, OWNER34, 5, [])


def rep_unit(l, n):
    t = NIL
    for _ in range(n):
        t = unit(t, l)
    return t


# ---- the A-R985 reading of a relocated Roots term
def tr_forest(r):                 # roots list -> forest: kf, then one marker per root
    if r == NIL:
        return ('kf',)
    return mark(tr_forest(r[1]), tr_body(r[2]))


def tr_body(k):                   # kids of a root -> copy heads
    if k == NIL:
        return NIL
    return copyh(tr_body(k[1]), tr_any(k[2]))


def tr_any(t):                    # everything deeper: ordinary nodes become req(0)
    tag = t[0]
    if tag == 'nil':
        return NIL
    if tag == 'node':
        return ('req', 0, tr_any(t[1]), tr_any(t[2]))
    if tag in ('unit', 'mark', 'copy'):
        return (tag, tr_any(t[1]), tr_any(t[2]))
    raise ValueError(tag)


# ---- the proposed moves, on the rightmost active position
def shift_levels(t, d_old, delta):
    tag = t[0]
    if tag in ('nil', 'kf'):
        return t
    if tag == 'req':
        c = t[1] + delta if t[1] >= d_old else t[1]
        return ('req', c, shift_levels(t[2], d_old, delta), shift_levels(t[3], d_old, delta))
    return (tag, shift_levels(t[1], d_old, delta), shift_levels(t[2], d_old, delta))


RULES = {}


def hit(name):
    RULES[name] = RULES.get(name, 0) + 1


def material(form, sib, s, d_old, d_new):
    """Image of a captured owner row hung at the exposed position: an ordinary node if
    the owner row is ordinary, otherwise a request with the owner row's frame."""
    s2 = shift_levels(s, d_old, d_new - d_old)
    if form[0] == 'node':
        return node(sib, s2)
    return ('req', form[1], sib, s2)


class Limit(Exception):
    pass


CALLS = [1]


def step(t, zone, form, frames):
    """frames: list of (owner form, list term) for the enclosing units, outermost first.
    form: owner form of the current Items list (('node',) or ('req',c))."""
    tag = t[0]
    d = len(frames)
    if zone == 'items':
        if tag == 'nil':
            raise ValueError('nil exposed')
        if tag == 'unit':
            i, l = t[1], t[2]
            if l == NIL:                                   # unit0
                hit('unit0/' + form[0] + ('' if d == 0 else '/inner'))
                return material(form, i, i, d, d)
            return unit(i, step(l, 'forest', form, frames + [(form, i)]))
        if tag == 'node':
            if t[2] == NIL:
                raise Limit('node leaf')
            return node(t[1], step(t[2], 'items', ('node',), frames))
        if tag == 'req':
            c, i, k = t[1], t[2], t[3]
            if k == NIL:                                   # NEW move (a)
                hit('req-leaf(items)/' + frames[c][0][0] + f'/c={c},d={d}')
                fform, s = frames[c]
                return material(fform, i, s, c, d)
            return ('req', c, i, step(k, 'items', ('req', c), frames))
    F_form, s = frames[-1]
    if zone == 'forest':
        if tag == 'kf':
            hit('kf/' + F_form[0])
            CALLS[0] = 4
            return mark(NIL, copyh(NIL, material(F_form, NIL, s, d - 1, d)))
        if tag == 'mark':
            l, b = t[1], t[2]
            if b == NIL:                                   # mark0
                hit('mark0/' + F_form[0])
                return material(F_form, l, s, d - 1, d)
            return mark(l, step(b, 'body', None, frames))
        if tag == 'node':
            if t[2] == NIL:
                raise Limit('forest node leaf')
            return node(t[1], step(t[2], 'items', ('node',), frames))
        if tag == 'req':
            c, i, k = t[1], t[2], t[3]
            if k == NIL:
                fform, s0 = frames[c]
                return material(fform, i, s0, c, d)
            return ('req', c, i, step(k, 'items', ('req', c), frames))
    if zone == 'body':
        if tag == 'copy':
            b, k = t[1], t[2]
            if k == NIL:                                   # copy
                hit('copy/' + F_form[0])
                return material(F_form, b, s, d - 1, d)
            return copyh(b, step(k, 'items', ('req', d - 1), frames))   # NEW (b)
        if tag == 'node':
            if t[2] == NIL:
                raise Limit('body node leaf')
            return node(t[1], step(t[2], 'items', ('node',), frames))
        if tag == 'req':
            c, i, k = t[1], t[2], t[3]
            if k == NIL:
                fform, s0 = frames[c]
                return material(fform, i, s0, c, d)
            return ('req', c, i, step(k, 'items', ('req', c), frames))
    raise ValueError((zone, tag))


def xstep(I):
    CALLS[0] = 1
    return step(I, 'items', ('node',), []), CALLS[0]


def M_raw(p):
    """M without the completion pass, to see whether completion acts."""
    return copied(p)


# ================================================================ Part 1 and Part 2 driver
def roots_from_shape(shape):
    """shape: nested lists; a list of root nodes, each a list of children, ... ;
    depth-1 entries are roots (markers), depth 2 kids (copy heads), deeper nodes.
    A child given as ('U', inner) is a unit whose forest is a marker with bare(inner)."""
    def items(lst):
        t = NIL
        for ch in lst:
            if isinstance(ch, tuple) and ch[0] == 'U':
                t = unit(t, mark(NIL, bare(ch[1])))
            else:
                t = node(t, items(ch))
        return t
    return items(shape)


SHAPES = {
    'nil': [],
    'leaf': [[]],
    'leaf;leaf': [[], []],
    'node{leaf}': [[[]]],
    'node{leaf,leaf}': [[[], []]],
    'node{node{leaf}}  (depth 3)': [[[[]]]],
    'node{node{leaf,leaf}}': [[[[], []]]],
    'node{node{node{leaf}}} (depth 4)': [[[[[]]]]],
    'node{node{leaf};leaf}': [[[[]], []]],
    'leaf;node{node{leaf}}': [[], [[[]]]],
    'node{node{U1}}  (= flatTerm 1)': [[[('U', 1)]]],
    'node{node{U2}}  (= flatTerm 2)': [[[('U', 2)]]],
    'node{node{U4}}  (= flatTerm 4)': [[[('U', 4)]]],
    'node{node{U1;U1}}': [[[('U', 1), ('U', 1)]]],
    'node{node{U1;leaf}}': [[[('U', 1), []]]],
    'node{node{leaf;U1}}': [[[[], ('U', 1)]]],
    'node{node{node{U1}}} (unit under req)': [[[[('U', 1)]]]],
    'node{node{U1};leaf}': [[[('U', 1)], []]],
    'leaf;node{node{U1}}': [[], [[('U', 1)]]],
}


def run_moves(I, nmax, log=None):
    """Apply the proposed term move and M side by side until the case is not M."""
    agree = 0
    t = I
    for _ in range(nmax):
        P = mk(xtape(t))
        assert is_blp(P), 'not a blp'
        c = case(P)
        if c != 'M':
            return agree, c, None
        try:
            t2, calls = xstep(t)
        except Limit as ex:
            return agree, 'term says limit: ' + str(ex), 'term/raw disagree on kind'
        Q = P
        for _ in range(calls):
            if case(Q) != 'M':
                return agree, c, f'only {_} M before {case(Q)}'
            Q = M(Q)
        R = mk(xtape(t2))
        if Q != R:
            return agree, c, ('MISMATCH', show(P), show(Q), show(R))
        agree += 1
        t = t2
    return agree, 'cap', None


if __name__ == '__main__':
    section('Part 1: the A-R985 reading reproduces tape(i,n) literally')
    bad = 0
    for name, shp in SHAPES.items():
        i = roots_from_shape(shp)
        for n in (1, 2, 3):
            lit = tape(i, n)
            rd = xtape(rep_unit(tr_forest(i), n))
            if lit != rd:
                bad += 1
                print('  reading differs:', name, n)
                print('   lit', show(mk(lit)))
                print('   rd ', show(mk(rd)))
    print('reading mismatches:', bad, 'of', 3 * len(SHAPES))
    # block itself: read(flatTerm 1) ++ node under head 12
    blk = rep_unit(mark(('kf',), copyh(NIL, unit(NIL, mark(NIL, bare(1))))), 1)
    print('block = unit nil (mark kf (copy nil (unit nil (mark nil (copy nil nil)))))'
          ' ++ node under 12:', xtape(blk) + [nodeRow(12, 13)] == BLOCK)

    section('Part 2: proposed moves vs M on literal tapes')
    tot = 0
    for name, shp in SHAPES.items():
        i = roots_from_shape(shp)
        for n in (1, 2, 3):
            I = rep_unit(tr_forest(i), n)
            agree, endcase, err = run_moves(I, 60)
            tot += agree
            print(f'  {name:40s} n={n}: {agree:3d} moves agree; stop: {endcase}' +
                  ('' if err is None else f'  ** {err if isinstance(err,str) else err[0]}'))
            if err and not isinstance(err, str):
                print('     P', err[1]); print('     M', err[2]); print('     T', err[3])
    print('total agreeing moves:', tot)


# ---- limits (expansion E) at term level; NEW: the leaf under a request repeats the request
def rep(h, n, x):
    for _ in range(n):
        x = h(x)
    return x


class TopLeaf(Exception):
    pass


def lim(t, m):
    n = 2 ** m
    tag = t[0]

    def isleaf(k):
        return k[0] == 'node' and k[2] == NIL

    if tag == 'node':
        if isleaf(t[2]):
            k2 = t[2][1]
            hit('LIM node-leaf')
            return rep(lambda j: node(j, k2), n, t[1])
        return node(t[1], lim(t[2], m))
    if tag == 'req':
        c = t[1]
        if isleaf(t[3]):
            k2 = t[3][1]
            hit('LIM req-leaf')
            return rep(lambda j: ('req', c, j, k2), n, t[2])
        return ('req', c, t[2], lim(t[3], m))
    if tag in ('unit', 'mark', 'copy'):
        if isleaf(t[2]):
            k2 = t[2][1]
            hit('LIM ' + tag + '-leaf')
            return rep(lambda j: (tag, j, k2), n, t[1])
        return (tag, t[1], lim(t[2], m))
    raise ValueError(tag)


def xlim(I, m):
    if I[0] == 'node' and I[2] == NIL:
        raise TopLeaf()
    return lim(I, m)


import random
RNG = random.Random(20261214)


def explore(I, budget, stats, depth=0):
    """Follow moves; at each limit check E(.,1) and E(.,2) and continue along E(.,1)."""
    t = I
    while budget > 0:
        budget -= 1
        P = mk(xtape(t))
        if not is_blp(P):
            stats['notblp'] += 1
            return budget
        c = case(P)
        if c == 'M':
            try:
                t2, calls = xstep(t)
            except Limit:
                stats['kind'] += 1
                return budget
            Q = P
            for _ in range(calls):
                Q = M(Q)
            if Q != mk(xtape(t2)):
                stats['move_bad'] += 1
                if stats['move_bad'] <= 3:
                    print('   move mismatch\n    P', show(P), '\n    M', show(Q), '\n    T', show(mk(xtape(t2))))
                return budget
            stats['move_ok'] += 1
            t = t2
        elif c == 'limit':
            try:
                for m in (1, 2):
                    if E(P, m) != mk(xtape(xlim(t, m))):
                        stats['lim_bad'] += 1
                        if stats['lim_bad'] <= 3:
                            print('   limit mismatch m', m, '\n    P', show(P), '\n    E', show(E(P, m)),
                                  '\n    T', show(mk(xtape(xlim(t, m)))))
                        return budget
                    stats['lim_ok'] += 1
            except TopLeaf:
                stats['topleaf'] += 1
                return budget
            t = xlim(t, RNG.choice((1, 1, 2)))
        else:
            stats['end_' + c] += 1
            return budget
    stats['budget'] += 1
    return budget


if __name__ == '__main__':
    from collections import Counter
    section('Part 3: moves and limits along the E(.,1) path, budget 120 calls each')
    allstats = Counter()
    for name, shp in SHAPES.items():
        i = roots_from_shape(shp)
        for n in (1, 2, 3):
            st = Counter()
            explore(rep_unit(tr_forest(i), n), 120, st)
            allstats.update(st)
            print(f'  {name:40s} n={n}: ' + ', '.join(f'{k}={v}' for k, v in sorted(st.items())))
    print('TOTAL', dict(allstats))
    section('Rules exercised (Part 3; limits counted twice, m=1,2)')
    for k in sorted(RULES):
        print(f'  {k:40s} {RULES[k]}')
