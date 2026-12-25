"""CNF arithmetic below omega^omega^omega and Sys.reflect counterexample checker (G27)."""
from functools import total_ordering

@total_ordering
class Ord:
    """Ordinal < eps_0 in Cantor Normal Form: tuple of (exp: Ord, coeff: int), strictly decreasing exps."""
    __slots__ = ('terms',)
    def __init__(self, terms=()):
        self.terms = tuple(terms)
    def __eq__(self, other):
        return self.terms == other.terms
    def __lt__(self, other):
        for (e1, c1), (e2, c2) in zip(self.terms, other.terms):
            if e1 != e2: return e1 < e2
            if c1 != c2: return c1 < c2
        return len(self.terms) < len(other.terms)
    def __hash__(self):
        return hash(self.terms)
    def is_zero(self):
        return len(self.terms) == 0
    def is_limit(self):
        return len(self.terms) > 0 and not self.terms[-1][0].is_zero()
    def le(self):
        """Last exponent (for nonzero ordinal)."""
        assert self.terms
        return self.terms[-1][0]
    def hd(self):
        """Leading exponent (for nonzero ordinal)."""
        assert self.terms
        return self.terms[0][0]
    def __add__(self, other):
        if self.is_zero(): return other
        if other.is_zero(): return self
        e_top = other.terms[0][0]
        kept = [(e, c) for (e, c) in self.terms if e >= e_top]
        if kept and kept[-1][0] == e_top:
            kept[-1] = (e_top, kept[-1][1] + other.terms[0][1])
            return Ord(kept + list(other.terms[1:]))
        return Ord(kept + list(other.terms))
    def __repr__(self):
        if not self.terms: return "0"
        parts = []
        for e, c in self.terms:
            if e.is_zero():
                parts.append(str(c))
            else:
                base = "w" if e == ONE else f"w^({e})"
                parts.append(base if c == 1 else f"{base}*{c}")
        return "+".join(parts)

ZERO = Ord(())
ONE = Ord(((ZERO, 1),))
def nat(n): return ZERO if n == 0 else Ord(((ZERO, n),))
def wpow(e, c=1): return Ord(((e, c),))
W = wpow(ONE)

def sub_left(a, b):
    """Unique delta such that a + delta = b (for a <= b)."""
    assert a <= b
    if a == b: return ZERO
    # Find first differing term
    i = 0
    while i < len(a.terms) and i < len(b.terms) and a.terms[i] == b.terms[i]:
        i += 1
    if i == len(a.terms):
        return Ord(b.terms[i:])
    if i < len(b.terms) and a.terms[i][0] == b.terms[i][0]:
        # a's coeff < b's coeff
        return Ord([(b.terms[i][0], b.terms[i][1] - a.terms[i][1])] + list(b.terms[i+1:]))
    # b's exponent > a's exponent at i
    return Ord(b.terms[i:])

def P_carlson(alpha):
    """Carlson's principal sum P(alpha) from A-R03."""
    if alpha.is_zero(): return ZERO
    res = ZERO
    for e, c in alpha.terms:
        piece = wpow(e) + P_carlson(e)
        for _ in range(c):
            res = res + piece
    return res

def lh(alpha):
    if alpha.is_zero(): return ZERO
    return alpha + P_carlson(alpha.le())

def le1(a, b):
    return a <= b <= lh(a)

def check_candidate(name, pred, triple, F, pool):
    """Check if triple=(a,b,c) reflects F into pool preserving pred."""
    a, b, c = triple
    assert pred(a, b, c), f"{name}: triple {triple} not in T"
    F = sorted(F)
    assert all(y < c for y in F)
    # Find active triples inside F
    act_F = [(x, y, z) for x in F for y in F for z in F if x < y < z and pred(x, y, z)]
    # Backtracking search for strictly increasing h: F -> pool
    # fixing y < a, h(b) = a if b in F, preserving act_F
    n = len(F)
    h = {}
    def dfs(idx, prev):
        if idx == n:
            for x, y, z in act_F:
                if not pred(h[x], h[y], h[z]):
                    return None
            return dict(h)
        y = F[idx]
        if y < a:
            if prev is not None and not (prev < y): return None
            h[y] = y
            return dfs(idx + 1, y)
        if y == b:
            if prev is not None and not (prev < a): return None
            h[y] = a
            return dfs(idx + 1, a)
        for cand in pool:
            if prev is not None and not (prev < cand): continue
            if y < b and not (cand < a): break
            if y > b and not (cand > a): continue
            h[y] = cand
            res = dfs(idx + 1, cand)
            if res is not None: return res
        return None
    res = dfs(0, None)
    print(f"[{name}] triple={triple}, F={F}, active_in_F={act_F}")
    print(f"   -> reflection in pool: {'FOUND ' + str(res) if res else 'NONE (REFUTED)'}")

def main():
    # Build a rich pool of ordinals below w^w^2
    pool = [nat(k) for k in range(8)]
    for k in range(1, 5):
        for m in range(5):
            pool.append(wpow(ONE, k) + nat(m))
    w2 = wpow(nat(2))
    for k in range(1, 4):
        for j in range(4):
            for m in range(4):
                pool.append(wpow(nat(2), k) + (wpow(ONE, j) if j else ZERO) + nat(m))
    ww = wpow(W)
    for e in [ZERO, ONE, nat(2), nat(3)]:
        for c in range(1, 3):
            for m in range(4):
                pool.append(ww + wpow(e, c) + nat(m))
    pool = sorted(set(pool))

    # 1. T_exp: le(a) > hd(b-a) and le(b) >= hd(c-b)
    def T_exp(a, b, c):
        if not (ZERO < a < b < c): return False
        return a.le() > sub_left(a, b).hd() and b.le() >= sub_left(b, c).hd()
    check_candidate("T_exp", T_exp, (w2 + W, w2 + W + ONE, w2 + W + nat(2)),
                    [w2, w2 + W, w2 + W + ONE], pool)

    # 2. T_0: le(a) > hd(c-a)
    def T_0(a, b, c):
        if not (ZERO < a < b < c): return False
        return a.le() > sub_left(a, c).hd()
    check_candidate("T_0", T_0, (w2, w2 + ONE, w2 + nat(3)),
                    [w2, w2 + ONE, w2 + nat(2)], pool)

    # 3. T_gap: le(a) > 0 and c < b + w^le(a)
    def T_gap(a, b, c):
        if not (ZERO < a < b < c): return False
        return a.le() > ZERO and c < b + wpow(a.le())
    check_candidate("T_gap", T_gap, (W, w2, w2 + ONE),
                    [W, wpow(ONE, 2), wpow(ONE, 2) + ONE, w2], pool)

    # 4. T_desc: le(a) > le(b) > le(c)
    def T_desc(a, b, c):
        if not (ZERO < a < b < c): return False
        return a.le() > b.le() > c.le()
    w3 = wpow(nat(3))
    pool2 = sorted(set(pool + [w3, w3 + w2, w3 + w2 + ONE, w3 + w2 + W]))
    check_candidate("T_desc", T_desc, (w3, w3 + w2, w3 + w2 + W),
                    [w3, w3 + w2, w3 + w2 + ONE], pool2)

    # 5. Verify Carlson R_1 finiteness of {a' < x : a' <=_1 x} on pool
    max_preds = max((sum(1 for a in pool if a < x and le1(a, x)), x) for x in pool)
    print(f"[Carlson R_1 check] max |{{a' < x : a' <=_1 x}}| over {len(pool)} ordinals = {max_preds[0]} (at {max_preds[1]})")

if __name__ == '__main__':
    main()
