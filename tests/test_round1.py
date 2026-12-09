"""Re-checks of the small facts the round-1 notes rely on.  Run: pytest -q tests"""
import itertools
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
for sub in ("A-reflection-algebra", "B-finite-reflection", "C-collatz"):
    sys.path.insert(0, os.path.join(ROOT, "tracks", sub, "code"))

import laver                      # noqa: E402
import injection_bracket as ib    # noqa: E402
import ref                        # noqa: E402
import collatz                    # noqa: E402


# ---- Track A ---------------------------------------------------------------------------
def test_laver_tables():
    assert all(laver.is_left_distributive(n) for n in range(5))
    assert [laver.period(n, 1) for n in range(10)] == [1, 1, 2, 4, 4, 8, 8, 8, 8, 16]
    assert laver.table(3)[1][1:] == [2, 4, 6, 8, 2, 4, 6, 8]
    assert all(laver.projection_is_hom(n) for n in range(1, 7))


def test_injection_bracket_not_free():
    x = "x"
    a = (x, (x, x))
    b = ((x, ((x, x), x)), (((x, x), x), x))
    memo = {}
    assert ib.ev_inj(a, memo) == ib.ev_inj(b, memo)
    assert laver.evaluate(a, 3) == 4 and laver.evaluate(b, 3) == 8
    # third left power is not increasing
    s1 = ib.bracket(ib.SH, ib.SH)
    t = ib.bracket(s1, ib.SH)
    assert t[:3] == (2, 1, 3)


def room(f, g, upto=40):
    """Room lemma criterion on a window: f(g(n+1)) - f(g(n)) >= f(n+1) - f(n)."""
    return all(f(g(n + 1)) - f(g(n)) >= f(n + 1) - f(n) for n in range(upto))


def test_room_lemma_instances():
    sh = lambda n: n + 1
    s1 = lambda n: 0 if n == 0 else n + 1          # the candidate sh[sh] with s(0) = 0
    assert room(sh, sh)
    assert not room(s1, sh)                          # so s1[sh] cannot exist: P1
    dbl = lambda n: 2 * n
    assert room(dbl, dbl)                            # gapped generator: room exists
    s = lambda n: 2 * n if n % 2 == 0 else 2 * n - 1  # a choice of dbl[dbl] different from dbl
    assert all(s(dbl(n)) == dbl(dbl(n)) for n in range(40))
    assert room(s, dbl)


# ---- Track B ---------------------------------------------------------------------------
def _solve(cnf):
    from pysat.solvers import Cadical153
    with Cadical153(bootstrap_with=[list(c) for c in cnf.clauses]) as S:
        if not S.solve():
            return None
        return {abs(l): l > 0 for l in S.get_model()}


def _decode_and_check(F, n, s):
    cnf = ref.ref_formula(F, n, s)
    model = _solve(cnf)
    if model is None:
        return False
    m = cnf.meta
    val = lambda v: model.get(v, False)
    lines = []
    for i in range(s):
        clause = {v + 1 for v in range(n) if val(m["P"][i][v])} | {-(v + 1) for v in range(n) if val(m["N"][i][v])}
        piv = [v + 1 for v in range(n) if val(m["X"][i][v])]
        assert len(piv) == 1
        piv = piv[0]
        left = [set(F[k]) for k in range(len(F)) if val(m["LA"][i][k])] + [lines[j] for j in range(i) if val(m["LL"][i][j])]
        right = [set(F[k]) for k in range(len(F)) if val(m["RA"][i][k])] + [lines[j] for j in range(i) if val(m["RL"][i][j])]
        assert len(left) == 1 and len(right) == 1
        L, R = left[0], right[0]
        assert piv in L and -piv in R
        assert (L - {piv}) | (R - {-piv}) <= clause      # resolvent, possibly weakened
        assert not any(-l in clause for l in clause)
        lines.append(clause)
    assert lines[-1] == set()
    return True


def test_ref_encoding_decodes_to_real_refutations():
    F, n = ref.complete(2)
    assert _decode_and_check(F, n, 3)
    assert ref.cadical(ref.ref_formula(F, n, 2), 30)["status"] == "UNSAT"
    F, n = ref.parity_cycle(3)
    assert _decode_and_check(F, n, 5)
    assert ref.cadical(ref.ref_formula(F, n, 4), 30)["status"] == "UNSAT"
    F, n = ref.chain(4)
    assert _decode_and_check(F, n, 4)


def test_reflection_formula_unsat():
    assert ref.cadical(ref.rfn_formula(2, 3, 2, 3), 30)["status"] == "UNSAT"


# ---- Track C ---------------------------------------------------------------------------
def test_minus_one_shadow():
    M, k = 36, 30
    n = M * 2 ** k - 1
    for j in range(k):
        assert n % M == M - 1
        nxt = collatz.T(n)
        assert nxt > n
        n = nxt


def test_parity_vector_determines_residue():
    k = 8
    seen = {}
    for n in range(1, 2 ** k + 1):
        x, vec = n, []
        for _ in range(k):
            vec.append(x % 2)
            x = collatz.T(x)
        seen.setdefault(tuple(vec), []).append(n)
    assert len(seen) == 2 ** k and all(len(v) == 1 for v in seen.values())


def test_survivor_count_against_enumeration():
    for k in (6, 10, 12):
        count = 0
        for vec in itertools.product((0, 1), repeat=k):
            a, ok = 0, True
            for j, b in enumerate(vec, 1):
                a += b
                if 3 ** a < 2 ** j:
                    ok = False
                    break
            count += ok
        assert count == dict((j, c) for j, c, _ in collatz.survivors(k))[k]


def test_two_trees():
    for n in range(1, 2000, 2):
        assert (2 * collatz.T(n)) // 3 == n
        assert [(3 * n + a) // 2 for a in (0, 1, 2) if (3 * n + a) % 2 == 0] == [collatz.T(n)]


def test_cycles_of_neighbours():
    assert set(collatz.cycles(3, -1, limit=200)["cycles_min_element_to_length"]) == {1, 5, 17}
    assert set(collatz.cycles(3, 1, limit=200)["cycles_min_element_to_length"]) == {1}
