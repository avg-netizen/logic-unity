"""A-R08.  Mixed sequences: node rows and continuation rows.

A *mixed sequence* describes a blp whose rows from the third on are of two kinds:
    ("N", par)   the node row  (0,1,2,i,i+1)/2        if par = 0,
                               (0,1,2,par,i,i+1)/3    if 3 <= par < i;
    ("C", x, y)  the continuation row (x, y, i, i+1)/1, 3 <= x < y < i,
where i is the row's own index.  Canonical patterns and forest patterns have only N rows;
Qi's p_ep is  N(0) N(3) C(3,4) N(5).

On such patterns Qi's operations reduce to three rules (notes/A-R08.md, Lemma M; checked
here against the general implementation in blp.py on every mixed sequence up to a bound):
    last row N(0):    successor type; delete it.
    last row N(a):    limit type; E(m) repeats the block of rows a..i-1 2^m times,
                      entries >= a shifted.
    last row C(x,y):  if some row y..i-1 has an entry strictly between x and y the pattern
                      is not copyable (delete the row); otherwise it is transient and M
                      appends a copy of rows y..i-1 with x -> y and entries >= y shifted.

NEST:  whenever a row i refers to a block start b (b = y for C(x,y), b = par for N(par)),
       every C row strictly inside, b <= i2 < i, has its own y >= b.
REF:   every par, x, y names an N row.

Theorem R: for a NEST + REF sequence s, rank(s) = rank of the pointer-sequence pattern
Phi(s), where Phi expands every C row in place, left to right.  Qi's p_ep violates NEST
in the one way that matters: its last row points at a C row.
"""
from __future__ import annotations

import itertools
import json
import sys

import blp as B
import forest_rank as fr
import qi_patterns as qp
import r1


# ---- representation -------------------------------------------------------------------
def to_blp(s):
    rows, steps = [(0, 1, 2), (0, 1, 2, 3)], [1, 1]
    for i, row in enumerate(s, 3):
        if row[0] == "N":
            if row[1] == 0:
                rows.append((0, 1, 2, i, i + 1)); steps.append(2)
            else:
                rows.append((0, 1, 2, row[1], i, i + 1)); steps.append(3)
        else:
            rows.append((row[1], row[2], i, i + 1)); steps.append(1)
    return tuple(rows), tuple(steps)


def from_blp(p):
    rows, steps = p
    if rows[:2] != ((0, 1, 2), (0, 1, 2, 3)):
        return None
    out = []
    for i, (r, l) in enumerate(zip(rows[2:], steps[2:]), 3):
        if r == (0, 1, 2, i, i + 1) and l == 2:
            out.append(("N", 0))
        elif len(r) == 6 and r[:3] == (0, 1, 2) and r[4:] == (i, i + 1) and l == 3 and 3 <= r[3] < i:
            out.append(("N", r[3]))
        elif len(r) == 4 and r[2:] == (i, i + 1) and l == 1 and 3 <= r[0] < r[1] < i:
            out.append(("C", r[0], r[1]))
        else:
            return None
    return tuple(out)


def entries(row):
    """References of a row to other rows (its own index is never between x and y)."""
    return (row[1],) if row[0] == "N" else (row[1], row[2])


def remap(row, f):
    return ("N", f(row[1]) if row[1] else 0) if row[0] == "N" else ("C", f(row[1]), f(row[2]))


def inert(s, i):
    """Row i (1-based from 3) is a C row whose block has an entry strictly inside (x, y)."""
    _, x, y = s[i - 3]
    return any(x < e < y for r in s[y - 3:i - 3] for e in entries(r))


# ---- the three rules ------------------------------------------------------------------
def step(s):
    """('zero',) | ('successor', s') | ('limit', E) | ('M', s') | ('del', s')."""
    if not s:
        return ("zero",)
    i = len(s) + 2
    row = s[-1]
    if row == ("N", 0):
        return ("successor", s[:-1])
    if row[0] == "N":
        a = row[1]
        head, block = s[:a - 3], s[a - 3:-1]

        def E(m):
            out = list(head)
            for c in range(2 ** m):
                sh = c * len(block)
                out.extend(remap(r, lambda e: e + sh if e >= a else e) for r in block)
            return tuple(out)
        return ("limit", E)
    _, x, y = row
    if inert(s, i):
        return ("del", s[:-1])
    L = i - y
    block = s[y - 3:-1]
    f = lambda e: y if e == x else (e + L if e >= y else e)
    return ("M", s[:-1] + tuple(remap(r, f) for r in block))


def rules_agree(s, mmax=2) -> bool:
    p = to_blp(s)
    st = step(s)
    c = B.case(p)
    if st[0] == "zero":
        return c == "zero"
    if st[0] == "successor":
        return c == "successor" and from_blp(B.delete(p)) == st[1]
    if st[0] == "limit":
        return c == "limit" and all(from_blp(B.E(p, m)) == st[1](m) for m in range(mmax + 1))
    if st[0] == "del":
        return c == "del"
    return c == "M" and from_blp(B.M(p)) == st[1]


# ---- conditions -----------------------------------------------------------------------
def nest(s) -> bool:
    for i, row in enumerate(s, 3):
        b = row[2] if row[0] == "C" else row[1]
        if not b:
            continue
        for i2 in range(b, i):
            r2 = s[i2 - 3]
            if r2[0] == "C" and r2[2] < b:
                return False
    return True


def ref(s) -> bool:
    return all(s[e - 3][0] == "N" for row in s for e in entries(row) if e)


# ---- expansion ------------------------------------------------------------------------
def phi(s):
    """Expand every C row in place.  Returns the pointer sequence (requires REF)."""
    seq = []                      # pointers of the nodes so far (node j is seq[j-1])
    rho = {}                      # row index -> node index, for N rows
    for i, row in enumerate(s, 3):
        if row[0] == "N":
            seq.append(rho[row[1]] if row[1] else 0)
            rho[i] = len(seq)
            continue
        if inert(s, i):
            continue
        nx, ny = rho[row[1]], rho[row[2]]
        block = seq[ny - 1:]
        L = len(block)
        seq.extend(ny if u == nx else (u + L if u >= ny else u) for u in block)
    return tuple(seq)


def all_mixed(n_rows, only=None):
    """All mixed sequences with n_rows rows after the two base rows."""
    def options(i):
        out = [("N", 0)] + [("N", a) for a in range(3, i)]
        out += [("C", x, y) for x in range(3, i) for y in range(x + 1, i)]
        return out

    def go(s):
        if len(s) == n_rows:
            yield tuple(s)
            return
        for r in options(len(s) + 3):
            yield from go(s + [r])
    yield from go([])


def theorem_R_facts(max_rows, mmax=2):
    """On every mixed sequence up to max_rows rows: the rules agree with blp.py; and on
    NEST + REF ones the conditions are preserved and Phi commutes with each rule."""
    total = good = 0
    kinds = {"successor": 0, "limit": 0, "M": 0, "del": 0}
    for n in range(1, max_rows + 1):
        for s in all_mixed(n):
            total += 1
            assert rules_agree(s), s
            if not (nest(s) and ref(s)):
                continue
            good += 1
            st = step(s)
            kinds[st[0]] += 1
            u = phi(s)
            if st[0] == "successor":
                assert nest(st[1]) and ref(st[1]) and u[-1] == 0 and phi(st[1]) == u[:-1], s
            elif st[0] == "limit":
                assert u[-1] > 0
                for m in range(mmax + 1):
                    t = st[1](m)
                    assert nest(t) and ref(t) and phi(t) == fr.repeat_subtree(u, m), (s, m)
            else:
                t = st[1]
                assert nest(t) and ref(t) and phi(t) == u, s
    return {"mixed sequences": total, "NEST+REF": good, "by last-row rule": kinds}


# ---- p_ep ------------------------------------------------------------------------------
P_EP = (("N", 0), ("N", 3), ("C", 3, 4), ("N", 5))


def W(j):
    return (("N", 0), ("N", 3)) + (("C", 3, 4),) * j


def tower(h):
    out = r1.ONE
    for _ in range(h):
        out = r1.power(out)
    return out          # tower(1) = w, tower(2) = w^w, ...


def p_ep_facts(jmax=9, mmax=3):
    assert to_blp(P_EP) == B.P_EP and not nest(P_EP)
    st = step(P_EP)
    assert st[0] == "limit" and all(st[1](m) == W(2 ** m) for m in range(mmax + 1))
    assert all(from_blp(B.E(B.P_EP, m)) == W(2 ** m) for m in range(mmax + 1))
    out = {}
    for j in range(1, jmax + 1):
        s = W(j)
        u = phi(s)
        assert nest(s) and ref(s) and qp.is_depth_first(u)
        assert fr.o(u) == tower(j + 1), j
        out[j] = {"nodes of Phi(W_j)": len(u), "o": "w^^%d" % (j + 1)}
    return out


# ---- independent cross-check: the raw recursion, with suprema guessed ------------------
class Unknown(Exception):
    pass


def sup_guess(seq):
    """Heuristic supremum of an increasing sequence of CNF ordinals."""
    if not all(a < b for a, b in zip(seq, seq[1:])):
        raise Unknown("not increasing")
    k = 0
    while all(len(s) > k for s in seq) and len({s[k] for s in seq}) == 1:
        k += 1
    beta = seq[0][:k]
    heads = [s[k] for s in seq if len(s) > k]
    if len(heads) < len(seq) - 1:
        raise Unknown("shape")
    exps = [h[0] for h in heads]
    if len(set(exps)) == 1:
        return r1.add(beta, r1.power(r1.add(exps[0], r1.ONE)))
    inc = [e for n, e in enumerate(exps) if n == 0 or e > exps[n - 1]]
    if exps == sorted(exps) and len(inc) >= 3:
        return r1.add(beta, r1.power(sup_guess(inc)))
    raise Unknown("shape")


def raw_rank(s, memo, budget):
    """Rank by the three rules alone.  Only pure forests are read off (Theorem O); C rows
    are never expanded.  Suprema are guessed from E(0..3)."""
    if s in memo:
        return memo[s]
    budget[0] -= 1
    if budget[0] < 0:
        raise Unknown("budget")
    st = step(s)
    if all(r[0] == "N" for r in s) and qp.is_depth_first(phi(s)):
        v = fr.o(phi(s))
    elif st[0] == "successor":
        v = r1.add(raw_rank(st[1], memo, budget), r1.ONE)
    elif st[0] in ("M", "del"):
        v = raw_rank(st[1], memo, budget)
    else:
        v = sup_guess([raw_rank(st[1](m), memo, budget) for m in range(4)])
    memo[s] = v
    return v


def cross_check(max_rows=6, budget=3000):
    """Theorem R against the raw recursion on every NEST + REF sequence with at least one
    C row whose expansion is depth-first."""
    agree = differ = unresolved = 0
    memo = {}
    for n in range(1, max_rows + 1):
        for s in all_mixed(n):
            if not (nest(s) and ref(s)) or all(r[0] == "N" for r in s):
                continue
            u = phi(s)
            if not qp.is_depth_first(u):
                continue
            try:
                v = raw_rank(s, memo, [budget])
            except (Unknown, RecursionError):
                unresolved += 1
                continue
            if v == fr.o(u):
                agree += 1
            else:
                differ += 1
    return {"agree": agree, "differ": differ, "unresolved within budget": unresolved}


# ---- limits over one continuation row ---------------------------------------------------
def height(a):
    """Nesting depth of the leading exponent."""
    h = 0
    while a:
        a = a[0][0]
        h += 1
    return h


def limit_over_C(seq, x, y, jmax=5):
    """For the forest `seq` (pointer sequence) followed by C(x, y) and a limit row pointing
    at it: the values o(Phi(F + C^j)), j = 1..jmax, and a reading of their supremum."""
    base = tuple(("N", u + 2 if u else 0) for u in seq)
    vals = []
    for j in range(1, jmax + 1):
        s = base + (("C", x, y),) * j
        if not (nest(s) and ref(s)):
            return None
        if inert(s, len(base) + 3):
            return {"inert": True}
        u = phi(s)
        if not qp.is_depth_first(u):
            return {"not depth-first from j": j}
        vals.append(fr.o(u))
    hs = [height(v) for v in vals]
    if all(a < b for a, b in zip(hs, hs[1:])):
        sup = "epsilon_0"       # heights unbounded, all values below epsilon_0
    else:
        try:
            sup = r1.show(sup_guess(vals[:4]))
        except Unknown:
            sup = "?"
    def name(v):
        h = height(v) - 1
        return r1.show(v) if h < 3 else ("w^^%d" % h if v == tower(h) else "between w^^%d and w^^%d" % (h, h + 1))
    return {"values": [name(v) for v in vals], "sup": sup}


def limit_table():
    out = {}
    for name, g in (("2", r1.nat(2)), ("w", r1.OMEGA), ("w+1", r1.add(r1.OMEGA, r1.ONE)),
                    ("w*2", r1.power(r1.ONE, 2)), ("w^2", r1.power(r1.nat(2))), ("w^w", r1.power(r1.OMEGA))):
        seq = qp.ps(g)
        n = len(seq) + 2
        out[name] = {"C(%d,%d)" % (x, y): limit_over_C(seq, x, y)
                     for x in range(3, n + 1) for y in range(x + 1, n + 1)}
    return out


if __name__ == "__main__":
    sys.setrecursionlimit(50000)
    n_rows = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    out = {"what": "mixed sequences: rules, NEST, expansion, and the rank of p_ep",
           "Theorem R facts (<= %d rows)" % n_rows: theorem_R_facts(n_rows),
           "Theorem R against the raw recursion (<= 6 rows)": cross_check(6, 2000),
           "p_ep: E(m) = W(2^m); rank of W(j) = tower of height j+1": p_ep_facts(),
           "limit over one continuation row": limit_table()}
    json.dump(out, sys.stdout, indent=1)
    print()
