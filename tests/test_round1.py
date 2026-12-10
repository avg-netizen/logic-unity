"""Re-checks of the small facts the round-1 notes rely on.  Run: pytest -q tests"""
import itertools
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
for sub in ("A-reflection-algebra", "B-finite-reflection", "C-collatz", "D-equational-reflection"):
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


# ---- Round 2, Track A ------------------------------------------------------------------
import embedding_algebra as ea    # noqa: E402


def test_compressed_laver_tables_agree():
    for n in range(0, 8):
        T = laver.table(n)
        N = 1 << n
        assert all(ea.mul(n, a, b) == T[a][b] for a in range(1, N + 1) for b in range(1, N + 1))


def test_canonical_embedding_algebra_initial_segment():
    M = 12
    assert [ea.e("x", k, M) for k in range(4)] == [1, 2, 4, 8]
    assert ea.e("x", 4, M) is None                      # the horizon: needs period 32
    assert [ea.cr(ea.left_power(m), M) for m in range(1, 17)] == [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4]
    jj = ("x", "x")
    assert ea.cr(jj, M) == ea.e("x", ea.cr("x", M), M) == 1   # cr(jj) = j(cr j)
    # e_ab(e_a(k)) = e_a(e_b(k)) with a = j, b = jj, k = 1:  e_j(e_jj(1)) = e_j(2) = 4
    assert ea.e(("x", jj), ea.e("x", 1, M), M) == ea.e("x", ea.e(jj, 1, M), M) == 4


def test_injection_bracket_fails_at_third_step_for_gapped_generator():
    """P2 on a window, for f(n) = 2n: (f[f])[f] is not increasing."""
    K = 64
    f = {n: 2 * n for n in range(K)}

    def br(f, g):
        inv = {v: k for k, v in f.items()}
        h = {}
        for n in range(K // 4):
            if n in inv:
                h[n] = f[g[inv[n]]]
            else:
                h[n] = n
        return h

    h = br(f, f)
    assert [h[n] for n in range(6)] == [0, 1, 4, 3, 8, 5]
    assert h[2] > h[3]          # already f[f] is not increasing for f = doubling
    # and for an increasing h the argument of P2 applies; check it on the shift-like case
    s1 = ib.bracket(ib.SH, ib.SH)
    t = ib.bracket(s1, ib.SH)
    c0, c1 = ib.crit(ib.SH), ib.SH[ib.crit(ib.SH)]
    assert t[c0] > t[c1]


# ---- Round 3, Track A ------------------------------------------------------------------
import r1                          # noqa: E402
import qi_patterns as qp           # noqa: E402


def test_r1_endpoint_small_cases():
    w = r1.OMEGA
    assert r1.endpoint(w) == r1.add(w, r1.ONE)                      # lh(w) = w + 1
    assert r1.resembles(w, r1.add(w, r1.ONE)) and not r1.resembles(w, r1.add(w, r1.nat(2)))
    ww = r1.power(w)
    assert r1.endpoint(ww) == r1.add(r1.add(ww, w), r1.ONE)         # lh(w^w) = w^w + w + 1
    assert not r1.resembles(r1.nat(3), r1.nat(4))                   # successors resemble nothing


def test_qi_pattern_sequences():
    w = r1.OMEGA
    assert qp.ps(r1.nat(3)) == (0, 0, 0)
    assert qp.ps(w) == (0, 1)
    assert qp.ps(r1.add(w, r1.ONE)) == (0, 1, 0)
    assert qp.ps(r1.power(r1.nat(2))) == (0, 1, 1)
    assert qp.ps(r1.power(w)) == (0, 1, 2)


def test_theorem_D_and_lemma_3_15_on_small_ordinals():
    U = r1.universe(6)
    assert all(r1.P(U[i]) < r1.P(U[i + 1]) for i in range(len(U) - 1))
    assert all(qp.theorem_D_holds(g) for g in U if g)
    assert all(qp.lemma_3_15_holds(g, 2) for g in r1.universe(5) if g)


def test_E_is_the_fundamental_sequence_by_hand():
    w = r1.OMEGA
    p = qp.blp_of(qp.ps(w))
    assert p[0] == ((0, 1, 2), (0, 1, 2, 3), (0, 1, 2, 3, 4), (0, 1, 2, 3, 4, 5))
    assert qp.E(p, 1) == qp.blp_of((0, 0))            # w[2] = 2
    pw = qp.blp_of(qp.ps(r1.power(w)))                # w^w
    assert qp.E(pw, 1) == qp.blp_of(qp.ps(r1.power(r1.nat(2))))   # (w^w)[2] = w^2
    # Qi's worked example of ap
    assert qp.ap((1, 2, 3, 7, 8), (2, 3, 6, 8, 9, 10), 2) == (1, 6, 8, 10, 11)
    assert qp.ap((1, 2, 3, 4), (2, 3, 6, 8, 9, 10), 2) is None


# ---- Round 2, Track C ------------------------------------------------------------------
import rewriting as rw             # noqa: E402


def test_rewriting_rules_respect_values():
    assert rw.value("<ff0>") == 12 and rw.value("<0f1>") == 19 and rw.value("<>") == 1
    assert rw.rules_respect_values(5)


def test_parikh_cycle_through_every_rule():
    cyc = rw.parikh_cycle()
    nonzero = [i for i in range(11) if any(rw.parikh_delta(i))]
    assert sorted(cyc) == nonzero and len(nonzero) == 9
    assert all(k >= 1 for k in cyc.values())
    total = [sum(cyc[i] * rw.parikh_delta(i)[k] for i in cyc) for k in range(5)]
    assert total == [0, 0, 0, 0, 0]
    assert rw.parikh_delta(2) == (0, 0, 0, 0, 0) and rw.parikh_delta(7) == (0, 0, 0, 0, 0)
    assert rw.execute_cycle(cyc)["returns_to_start_counts"]


def test_dimension_one_impossible_spot_checks():
    rev = [(l[::-1], r[::-1]) for l, r in rw.RULES]
    assert rw.dimension_one(rw.RULES, 1, 1) == "unsat"       # extended, strict t> -> 2>
    assert rw.dimension_one(rw.RULES, 0, 10) == "unsat"      # weakly monotone, strict <2 -> <ft
    assert rw.dimension_one(rev, 0, 0) == "unsat"            # reversed, weakly monotone, strict f> -> >
    # sanity: the solver does find interpretations when one rule is dropped from the constraints
    sub = [r for r in rw.RULES if r != ("t>", "2>")]
    assert rw.dimension_one(sub, 1, 0) == "sat"
    # ... but not when a rule such as <2 -> <ft is dropped: the obstruction is robust
    sub = [r for r in rw.RULES if r != ("<2", "<ft")]
    assert rw.dimension_one(sub, 1, 0) == "unsat"


def test_structured_segments_small():
    for p in (1, 2, 3, 4):
        a, b, c, d = "<" + "t" * p + ">", "<" + "2" * p + ">", "<f" + "2" * p + ">", "<" + "1" * p + ">"
        assert rw.derives(a, b, {1, 7}) and rw.derives(b, c, {10, 7, 1}) and rw.derives(c, d, {4, 0})
        assert rw.value(b) == rw.T(rw.value(b)) * 0 + 2 * 3 ** p - 1
    assert rw.derives("<111>", "<01>", {9, 3, 6, 2, 4, 0})


def test_published_interpretation_matches_the_paper():
    I = rw.YAH_EXAMPLE_4_3
    # the paper displays [f>](x) = (2 0; 1 0)x + (2;1) and [t>](x) = (4 0; 7 0)x + (5;8)
    assert rw.interpret("f>", I, (0, 0)) == (2, 1) and rw.interpret("t>", I, (0, 0)) == (5, 8)
    assert rw.interpret("f>", I, (1, 0)) == (4, 2) and rw.interpret("t>", I, (1, 0)) == (9, 15)
    # further displayed products: [f0] = (9 7; 7 2)x + (3;2), [t0] = (13 17; 29 26)x + (6;11)
    assert rw.interpret("f0", I, (0, 0)) == (3, 2) and rw.interpret("t0", I, (0, 0)) == (6, 11)
    assert rw.interpret("t0", I, (1, 0)) == (19, 40) and rw.interpret("t0", I, (0, 1)) == (23, 37)
    # the trajectory 3 -> 5 -> 5 -> 8 -> ... -> 1 evaluated at x = (1,1).  The paper prints
    # 79, 78, 68, 62, 41, 40, 26, 14, 12; seven of the nine agree, and the two strings that
    # contain t give 84 and 69 with the interpretation as printed (v_t = (1,1), which the
    # displayed rule inequalities require).
    traj = ["<t>", "<2>", "<ft>", "<f2>", "<1f>", "<fff>", "<ff>", "<f>", "<>"]
    vals = [rw.interpret(s, I, (1, 1))[0] for s in traj]
    assert vals == [84, 78, 69, 62, 41, 40, 26, 14, 12]
    assert all(a > b for a, b in zip(vals, vals[1:]))
    chk = rw.published_interpretation_check(6)
    assert not chk["rules_strict_at_sample_points"]["f1->0t"]
    assert sum(chk["rules_strict_at_sample_points"].values()) == 10


# ---- Round 4, Track A ------------------------------------------------------------------
import qi_transfer as qt           # noqa: E402


def test_finite_laver_steel():
    assert all(qt.fls_holds(n) for n in range(0, 8))
    assert [qt.longest_application_chain(n) for n in range(1, 7)] == [1, 3, 7, 15, 31, 63]


def test_linedness_lower_bound_and_sharpness_small():
    arr = qt.arrows(12, 6, 40)
    lin = qt.linedness(arr)
    assert all(end - c >= 2 ** m for (c, start, end), m in lin.items())
    assert lin[(0, 1, 2)] == 1 and lin[(0, 1, 4)] == 2 and lin[(0, 1, 8)] == 3


def test_base_facts_of_qi_in_the_canonical_algebra():
    M = 12
    j11, j3 = ea.left_power(11), ea.left_power(3)
    assert [ea.cr("x", M), ea.e("x", 0, M), ea.e("x", 1, M), ea.e("x", 2, M)] == [0, 1, 2, 4]
    assert [ea.cr(j3, M), ea.e(j3, 0, M), ea.e(j3, 2, M)] == [0, 2, 4]        # kappa_0 -> kappa_2 -> kappa_3
    assert [ea.cr(j11, M), ea.e(j11, 0, M), ea.e(j11, 1, M)] == [0, 2, 4]     # Lemma 3.1, first two arrows
    assert ea.e(j11, 2, M) is None                                           # third arrow is past the horizon


def test_refuted_guess_about_powers_of_two_minus_one():
    M = 12
    assert ea.e(ea.left_power(3), 2, M) == 4          # k = 2: gamma_2 -> gamma_4
    assert ea.e(ea.left_power(7), 3, M) is None       # k = 3: not gamma_6
    assert not qt.doubling_holds(4, 1) and qt.doubling_holds(4, 2)


# ---- Round 5, Track A ------------------------------------------------------------------
import blp as BL                   # noqa: E402


def test_blp_operations_reproduce_the_papers_worked_examples():
    assert BL.copied(BL.EX_COPY_1[0]) == BL.EX_COPY_1[1]
    assert BL.copied(BL.EX_COPY_2[0]) == BL.EX_COPY_2[1]
    assert BL.copied(BL.EX_COPY_2[1]) is None                 # "is not copyable"
    assert BL.E(BL.EX_E_2[0], 2) == BL.EX_E_2[1]
    assert BL.fullcomp(BL.EX_FULLCOMP_5[0], 5) == BL.EX_FULLCOMP_5[1]
    assert BL.E(BL.EX_CASE3[0], 2) == BL.EX_CASE3[1]


def test_blp_named_patterns_are_derived_as_the_paper_says():
    for name in ("P_START", "P_FIG17", "P_FIG18", "P_INIT", "P_PRIME", "P_OMEGA", "P_BO", "P_EPS0_FIG", "P_EP"):
        assert BL.is_blp(getattr(BL, name)), name
    assert BL.chain(BL.P_FIG17, "M.M") == BL.P_FIG18
    assert BL.chain(BL.P_START, "del.M.M.M.M.E(1).E(1).E(1)") == BL.P_PRIME
    assert BL.chain(BL.P_INIT, "del.del.E(1).M.del.M.del.del.E(1).M.del.del") == BL.P_BO
    assert BL.chain(BL.P_BO, "del.M.M.del.M") == BL.P_EPS0_FIG
    # the canonical patterns agree with the general implementation
    w = r1.OMEGA
    assert qp.blp_of(qp.ps(w)) == BL.P_OMEGA
    assert qp.blp_of(qp.ps(r1.add(w, r1.nat(2)))) == BL.P_PRIME
    assert all(BL.E(qp.blp_of(qp.ps(g)), 2) == qp.E(qp.blp_of(qp.ps(g)), 2)
               for g in r1.universe(5) if g and g[-1][0] != r1.ZERO)


def test_recursion_on_small_general_patterns():
    import blp_census as bc
    memo = {}
    assert bc.ordinal(BL.P_OMEGA, [5000], memo) == r1.OMEGA
    two = BL.parse([0, 1, 2, -1, 0, 1, 2, 3, -1, 0, 1, 2, 3, 4, -2, 3, 4, 5, -1])
    four = BL.parse([0, 1, 2, -1, 0, 1, 2, 3, -1, 0, 1, 2, 3, 4, -2, 0, 1, 3, 4, 5, -2])
    assert bc.ordinal(two, [5000], memo) == r1.nat(2)
    assert bc.ordinal(four, [5000], memo) == r1.nat(4)
    assert sum(1 for _ in bc.all_blps(3)) == 7 and sum(1 for _ in bc.all_blps(4)) == 112
    # the four-row pattern whose M chain does not stop
    assert bc.m_chain(bc.STUBBORN, 20) == [4, 5, 5, 8, 10, 10, 11, 11, 11, 13, 14, 14, 14, 22, 29, 29, 29, 35, 40, 41]
    # p_ep: the limit row points at a row whose critical point is a node, not the base
    rows = BL.P_EP[0]
    pointer = rows[-1][-3]
    assert rows[pointer - 1] == (3, 4, 5, 6) and rows[pointer - 1][0] != 0


# ---- Round 3, Track C ------------------------------------------------------------------
import desc_cnf as dc              # noqa: E402
import desc_leaves as dl           # noqa: E402


def test_desc_cnf_encoding():
    for k, J_expected in ((4, 7), (5, 59)):
        J, top = dc.brute(k)
        assert J == J_expected
        W = top.bit_length() + 1
        assert _solve(type("C", (), {"clauses": dc.desc_cnf(k, J, W).cl})()) is None      # unsatisfiable
        model = _solve(type("C", (), {"clauses": dc.desc_cnf(k, J - 1, W).cl})())
        assert model is not None
        n = sum(1 << i for i in range(k) if model.get(2 + i, False))
        x, steps = n, 0                                   # the model's n really needs J steps
        while x >= n:
            x, steps = dc.T(x), steps + 1
        assert steps == J
    # safe width never overflows: 2^k * 1.5^J < 2^W
    assert all(2 ** k * 1.5 ** J < 2 ** dc.safe_width(k, J) for k in (4, 9, 13) for J in (10 * k, 20 * k))


def test_sieve_tree_size_and_leaves_are_refuted():
    S = dc.survivors(9)
    for k in (4, 5, 6, 7):
        J, _ = dc.brute(k)
        assert len(dl.leaves(k, J)) == 1 + 1 + sum(S[j] for j in range(1, k))
    J, W, ncl, rows = dl.leaf_costs(6)
    assert not any(sat for (_, _, _, sat, _) in rows)
    assert sum(1 for r in rows if r[2]) >= len(rows) // 2      # most leaves close by unit propagation


# ---- Round 4, Track C ------------------------------------------------------------------
def test_survivor_orbits_hardly_coalesce():
    import coalescence as co
    c = co.coalescence(12)
    assert c[0] == (226, 211)                      # survivors at depth 12, distinct values of T^12
    c = co.coalescence(14)
    assert c[0][0] == 734 and 1.0 <= c[0][0] / c[0][1] < 1.1


def test_certified_cube_cover_is_far_below_the_sieve():
    import cube_cover as cc
    r = cc.min_cover(7, time_limit=60)
    assert r["min_cover"] == 4 and r["lp_lower_bound"] == 4.0
    S = dc.survivors(7)
    assert 1 + 1 + sum(S[j] for j in range(1, 7)) == 21      # sieve leaves at k = 7
    r = cc.min_cover(5, time_limit=60)
    assert r["min_cover"] == 2


def test_vectorized_orbit_scan_agrees():
    import desc_scale as ds
    for k in (5, 9, 12):
        J, top = dc.brute(k)
        assert ds.brute_np(k) == (J, max(top, (1 << k) - 1))


# ---- Round 5, Track C ------------------------------------------------------------------
def test_triangular_interpretations_are_excluded():
    import triangular as tr
    assert tr.unitriangular(2, 0) == "unsat" and tr.unitriangular(2, 8) == "unsat"
    assert tr.unitriangular(3, 1, timeout_s=60) == "unsat"
    assert tr.triangular01_dim2(4) == ["unsat"]
    assert tr.general_dim2_bounded(10, 1) == "unsat"
    # sanity: without the odd step, additive weights (unitriangular, dimension 1) do work
    sub = [r for r in rw.RULES if r != ("t>", "2>")]
    assert tr.unitriangular(1, 0, rules=sub) == "sat"
    assert tr.unitriangular(1, 0) == "unsat"


# ---- Round 6, Track A ------------------------------------------------------------------
def test_canonical_notation_is_ordered_lexicographically():
    U = r1.universe(7)
    seqs = [qp.ps(g) for g in U]
    assert all(seqs[i] < seqs[i + 1] for i in range(len(U) - 1))


def test_where_the_named_patterns_leave_the_canonical_form():
    crit = lambda p: [r[0] for r in p[0]]
    assert set(crit(BL.P_OMEGA)) == {0}
    assert crit(BL.P_EP) == [0, 0, 0, 0, 3, 0] and BL.P_EP[0][-1][-3] == 5
    assert crit(BL.P_EPS0_FIG) == [0, 0, 0, 0, 0, 0, 5, 0] and BL.P_EPS0_FIG[0][-1][-3] == 7
    assert crit(BL.P_BO) == [0, 0, 0, 0, 0, 2, 0]            # a row moving the base cardinal
    assert set(crit(BL.P_INIT)) == {0} and max(len(r) for r in BL.P_INIT[0]) == 8


# ---- Round 7, Track A ------------------------------------------------------------------
def test_proposition_S_and_short_rows():
    import short_rows as sr
    import blp_rank as brk
    res = sr.proposition_S(6)
    assert res["mismatches"] == 0 and res["ordinals"] > 50
    assert sr.S_continue((0, 1)) == (0, 1, 2) and sr.S_continue((0, 0)) == (0, 0, 0)
    assert sr.S_continue((0, 1, 1)) == (0, 1, 1, 1) and sr.S_continue((0, 1, 0)) == (0, 1, 0, 0)
    # canonical recognition
    assert all(brk.decode_canonical(qp.blp_of(qp.ps(g))) == g for g in r1.universe(6))
    assert brk.decode_canonical(BL.P_EP) is None
    # one short row on p_omega: double the tree, double the child, deepen
    memo = {}
    p = qp.blp_of(qp.ps(r1.OMEGA))
    rk = lambda q: brk.rank(q, [5000], memo, [])
    assert rk(sr.with_rows(p, (3, 5, 6), 1)) == r1.power(r1.ONE, 2)                 # w*2
    assert rk(sr.with_rows(p, (4, 5, 6), 1)) == r1.power(r1.nat(2))                 # w^2
    assert rk(sr.with_rows(p, (3, 4, 5, 6), 1)) == r1.power(r1.OMEGA)               # w^w
    # limit over S from the base 2: 3, 5, 17
    p2 = qp.blp_of(qp.ps(r1.nat(2)))
    q = sr.with_rows(p2, (3, 4, 5, 6), 1, (0, 1, 2, 5, 6, 7), 3)
    assert [rk(BL.E(q, m)) for m in (0, 1, 2)] == [r1.nat(3), r1.nat(5), r1.nat(17)]
    # p_ep is exactly "p_omega + S + limit row", and its first term is w^w
    assert sr.with_rows(p, (3, 4, 5, 6), 1, (0, 1, 2, 5, 6, 7), 3) == BL.P_EP
    assert rk(BL.E(BL.P_EP, 0)) == r1.power(r1.OMEGA)


# ---- Round 8, Track A ------------------------------------------------------------------
def test_theorem_O_forest_rank_in_any_order():
    import forest_rank as frk
    res = frk.theorem_O_facts(6)
    assert res["forests"] == 1 + 2 + 5 + 14 + 42 + 132
    assert res["E(m) >= o(F)[2^m] for m<=3"] == res["limit_type"]
    # out of canonical order: w, then w^w
    assert frk.o((0, 1, 0, 3, 4)) == r1.power(r1.OMEGA)
    # canonical order agrees with round 3
    assert all(frk.o(qp.ps(g)) == g for g in r1.universe(6))
    # root lemma on sequences that are not depth-first
    assert frk.value((0, 0, 1)) == r1.OMEGA
    assert frk.value((0, 1, 0, 1)) == r1.power(r1.nat(2))
    assert frk.value((0, 1, 2, 0, 1)) == r1.power(r1.add(r1.OMEGA, r1.ONE))
    assert frk.value((0, 1, 2, 0, 2)) is None


def test_mixed_sequences_and_the_rank_of_p_ep():
    import mixed as mx
    import forest_rank as frk
    res = mx.theorem_R_facts(5)
    assert res["mixed sequences"] > 500 and res["NEST+REF"] > 200
    assert mx.to_blp(mx.P_EP) == BL.P_EP and mx.from_blp(BL.P_EP) == mx.P_EP
    assert not mx.nest(mx.P_EP)
    # the fundamental sequence of p_ep consists of NEST sequences; ranks are towers
    for m in range(3):
        assert mx.from_blp(BL.E(BL.P_EP, m)) == mx.W(2 ** m)
    for j in range(1, 7):
        u = mx.phi(mx.W(j))
        assert mx.nest(mx.W(j)) and mx.ref(mx.W(j)) and qp.is_depth_first(u)
        assert frk.o(u) == mx.tower(j + 1)
    assert mx.phi(mx.W(2)) == (0, 1, 2, 2, 4)
    # an inert continuation row, and a redirect
    s = (("N", 0), ("N", 3), ("N", 0), ("N", 5), ("C", 3, 6))
    assert mx.step(s)[0] == "del" and BL.case(mx.to_blp(s)) == "del"
    s = (("N", 0), ("N", 3), ("N", 3), ("C", 3, 5))
    assert mx.step(s) == ("M", (("N", 0), ("N", 3), ("N", 3), ("N", 5)))
    # limits over one continuation row
    t = mx.limit_table()
    assert t["2"]["C(3,4)"]["values"][:4] == ["3", "5", "9", "17"] and t["2"]["C(3,4)"]["sup"] == "w"
    assert t["w"]["C(3,4)"]["sup"] == "epsilon_0" and t["w^2"]["C(4,5)"]["sup"] == "w^(w)"
    # Theorem R against the raw recursion
    cc = mx.cross_check(5, 1500)
    assert cc["differ"] == 0 and cc["agree"] > 100


# ---- Round 6, Track C ------------------------------------------------------------------
def test_pumping_lemma_and_orbit_certificates():
    import orbit_certificates as ocf
    # pumping lemma on small instances, and its sharpness
    assert ocf.dominates("<abab" + "ab" + "b>", "<abab" + "b>", 3)
    assert ocf.dominates("<aaa>", "<aa>", 3) and not ocf.dominates("<aa>", "<a>", 3)
    assert not ocf.dominates("<aababa>", "<aaba>", 3)          # n = d - 2
    # the degree-2 and degree-3 certificates, by enumeration
    assert ocf.dominates("<20202>", "<202>", 2) and not ocf.dominates("<20202>", "<202>", 3)
    assert ocf.dominates("<t1111>", "<t11>", 3)
    v = ocf.verify(("2", "02", "", 1, 2))
    assert v["values"] == [47, 425] and v["rules_used"] == 11
    v = ocf.verify(("t", "1", "", 2, 4))
    assert v["values"] == [31, 283] and v["rules_used"] == 11 and v["degree"] == 3
    # the certificate for dimensions up to 8
    v = ocf.verify(("", "f", "tt", 7, 9))
    assert v["values"] == [515, 2051] and v["degree"] == 8 and v["rules_missing"] == []
    # derivations of Theorem G
    assert all(c["derivable"] for c in ocf.necklace_chains(5).values())
    # the factor ">t" never increases: no right-hand side starts with t or contains ">t"
    from rewriting import RULES as RR
    assert not any(r.startswith("t") or ">t" in r for _, r in RR)


# ---- Round 9, Track A ------------------------------------------------------------------
def test_unit_forests_and_ranks_below_phi_2_0():
    import units as un
    import eps_ord as eo
    import mixed as mx
    # ordinal arithmetic with epsilon numbers
    e0, e1 = eo.eps(eo.ZERO), eo.eps(eo.ONE)
    assert eo.omega_pow(e0) == e0 and eo.lt(eo.g(eo.g(eo.g(e0))), e1)
    assert eo.cmp(eo.add(eo.nat(5), e0), e0) == 0 and eo.lt(e0, eo.add(e0, eo.ONE))
    assert eo.J(eo.ONE, eo.ZERO) == e0 and eo.J(eo.ONE, e0) == e1
    assert eo.J(eo.nat(2), eo.ZERO) == eo.eps(eo.OMEGA) and eo.J(e0, eo.ZERO) == eo.eps(e0)
    t = eo.ZERO
    for _ in range(4):
        t = eo.g(t)
    assert eo.show(t) == "w^(w^(w))" and eo.lt(t, e0)
    # p_ep and its neighbours
    V = lambda *rows: un.V(un.from_rows(*rows))
    P = un.P_EP
    assert mx.to_blp(P) == BL.P_EP and V(*P) == e0
    assert eo.show(V(*P, ("N", 3))) == "w^(e_0 + 1)"                       # e_0 * w
    assert V(*P, ("C", 3, 4), ("N", 7)) == e1
    assert V(("N", 0), ("N", 3), ("C", 3, 4), ("N", 5), ("N", 5)) == eo.eps(eo.OMEGA)
    assert V(("N", 0), ("N", 3), ("C", 3, 4), ("N", 5), ("N", 6), ("C", 6, 7), ("N", 8)) == eo.eps(e0)
    # the rules stay inside the class and the valuation follows them
    res = un.theorem_J_facts(6)
    assert res["with a continuation row"] == 433 and res["with a unit inside a limit forest"] == 17
    # not a unit forest: a continuation row at a root, a reference into a closed unit
    assert un.parse((("N", 0), ("N", 0), ("C", 3, 4))) is None
    assert un.parse(P + (("N", 0), ("N", 6))) is None
    # agreement with the proved towers of round 8 on the first term of p_ep
    assert V(("N", 0), ("N", 3), ("C", 3, 4)) == eo.omega_pow(eo.OMEGA)


# ---- Round 7, Track C ------------------------------------------------------------------
def test_self_embedding_and_general_matrix_pumping():
    import orbit_certificates as ocf
    # Theorem S: the certificate 47 -> 425 is an embedding
    assert ocf.embeds("<202>", "<20202>") and not ocf.embeds("<20202>", "<202>")
    assert ocf.embeds("<f1>", "<ff1>") and not ocf.embeds("<tf1>", "<ff1t>")
    # general pumping lemma on random natural matrices
    tests, fails = ocf.matrix_pumping_check(trials=800, seed=2)
    assert tests > 3000 and fails == 0
    # the period is needed in dimension 3: swap of states 2 and 3
    A = [[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]]
    mul = lambda X, Y: [[sum(X[i][k] * Y[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
    A2 = mul(A, A); A3 = mul(A2, A); A4 = mul(A2, A2)
    assert any(A3[i][j] < A2[i][j] for i in range(4) for j in range(4))
    assert all(A4[i][j] >= A2[i][j] for i in range(4) for j in range(4))
    # which dimensions each pumped pair excludes for natural matrix interpretations
    assert ocf.lcm_upto(0) == 1 and ocf.lcm_upto(3) == 6
    assert ocf.natural_dimension(("2", "02", "", 1, 2)) == 2
    assert ocf.natural_dimension(("t", "1", "", 2, 4)) == 3
    assert ocf.natural_dimension(("t", "f", "1", 4, 6)) == 3
    assert ocf.natural_dimension(("t", "f", "1", 3, 6)) == 2      # difference 3 is odd
    v = ocf.verify(("t", "f", "1", 4, 6))
    assert v["values"] == [145, 577] and v["rules_missing"] == []


# ---- Round 8, Track C ------------------------------------------------------------------
def test_counterexample_to_the_first_statement_of_theorem_P():
    """The potential of lean/LogicUnity/TrackC/ProofsParikh.lean, checked on strings."""
    from rewriting import RULES as RR
    V = lambda w: int(">" in w and any(ch in "ft012" for ch in w))
    for l, r in RR:
        for u in ("", "f", "<", ">", "02", "<t"):
            for v in ("", ">", "1", "t>"):
                assert V(u + r + v) <= V(u + l + v)
    assert V("f>") == 1 and V(">") == 0


# ---- Round 11, Track A -----------------------------------------------------------------
def test_a_row_of_new_shape_adds_a_level_of_nesting():
    import nest_rows as nr
    import eps_ord as eo
    f = nr.nest_row_facts()
    assert f["rank"] == "e_(e_(e_0))" and f["E(0) rank"] == "e_(e_(e_0))"
    assert f["limit row over it: type"] == "limit"
    assert f["E(1) reaches a unit forest by transient steps"] is False
    v0, rows = nr.new_shape_rows(nr.un.P_EP)
    assert v0 == "e_0" and {"row": [3, 4, 5, 7, 8], "step": 2, "rank": "e_w"} in rows


# ---- Round 10, Track C -----------------------------------------------------------------
def test_certificate_for_real_dimension_two():
    """Finite data behind lean/LogicUnity/TrackC/ProofsDim2Real.lean."""
    import orbit_certificates as ocf
    from rewriting import value as val
    assert "<f2>" in {v for _, v in ocf.succ("<ft>")} and "<ft>" in {v for _, v in ocf.succ("<2>")}
    assert (val("<2>"), val("<f2>")) == (5, 8)
    used, path, nback = ocf.rules_on_paths("<000>", "<00022>")
    assert (val("<000>"), val("<00022>")) == (27, 251)
    assert len(used) == 11 and len(path) - 1 == 138


# ---- Round 13, Track A -----------------------------------------------------------------
def test_transfer_rows_rule():
    import transfer_rows as tr
    res = tr.rule_check(6)
    assert res["transient"] > 5000 and res["M equals the predicted copy"] == res["transient"]
    eff = {k: tr.effect(*v) for k, v in tr.EXAMPLES.items()}
    assert eff["p_ep, own triple (3,4,5)"] == ("e_0", "e_w")
    assert eff["rank e_(e_0), crossing triple (3,4,7)"] == ("e_(e_0)", "e_(e_(e_0))")


# ---- Round 14, Track A -----------------------------------------------------------------
def test_generator_rows():
    import gen_rows as gr
    res = gr.rule_last_row(6)
    assert res["transient"] > 5000 and res["M equals the predicted copy"] == res["transient"]
    facts = gr.theorem_R_prime_facts(8)
    assert facts["closed and commuting"] > 1000 and not facts["failures"]
    phi = gr.phi2_facts(2)
    assert phi["is a blp"] and phi["type"] == "limit" and not phi["in the class"]
    assert [t["rank"] for t in phi["terms"]] == ["e_(w^(w))", "e_(e_(w^(w)))", "e_(e_(e_(e_(w^(w)))))"]
    assert all(t["in the class"] and t["expansion is the unit forest P(2^m)"] for t in phi["terms"])


# ---- Round 1, Track D -------------------------------------------------------------------
def test_seeded_census():
    import seeded_census as sc
    rows = {r["N"]: r for r in sc.census(8, 6)}
    assert [rows[n]["LD tables"] for n in range(1, 9)] == [1, 1, 0, 1, 0, 0, 0, 1]
    assert all(rows[n]["LD flat"] == 0 for n in range(2, 9))
    assert all(rows[n]["RD tables"] == 1 and rows[n]["RD table is a*b = a+1"] for n in range(1, 9))
    assert [rows[n]["medial tables"] for n in range(1, 7)] == [1, 2, 3, 6, 5, 11]
    assert all(rows[n]["medial tables"] == rows[n]["medial tables (solver)"] for n in range(1, 7))
    assert all(rows[n]["medial with right identity"] == 1 for n in range(1, 7))


# ---- Round 15, Track A -----------------------------------------------------------------
def test_above_phi2_structure():
    import gen_rows as gr
    facts = gr.above_phi2_facts(2)
    assert all(v is True for k, v in facts.items() if k not in ("PSI2", "PSI_W"))


# ---- Round 2, Track D -------------------------------------------------------------------
def test_law_census():
    import law_census as lc
    c = lc.census()
    assert c["laws"] == 69
    assert c["classes"]["only flat tables on Z_4"] == 11
    assert len(c["laws with one to three non-flat tables"]) == 4


def test_laver_rows_zero_and_top():
    # the two rows used by the finite wall (Lean: ld_row_zero, ld_row_top), on Laver tables
    for n in range(1, 6):
        N = 2 ** n
        t = laver.table(n)
        assert all(t[N][b] == b for b in range(1, N + 1))
        assert all(t[N - 1][b] == N for b in range(1, N + 1))


# ---- Round 17, Track A -----------------------------------------------------------------
def test_veblen_notation():
    import veb as v
    Z, w = v.ZERO, v.OMEGA
    e0, p20 = v.eps(Z), v.phi(2, Z)
    # instances that are kernel-checked in Lean
    assert v.J(v.ONE, Z) == e0                                    # J_one_zero
    assert v.J(v.nat(2), e0) == v.eps(w)                          # J_eps, c = 1
    assert v.J(w, Z) == v.eps(v.omega_pow(w))                     # J_zero_of_omega_le
    assert v.J(p20, Z) == p20 and v.eps(p20) == p20 and v.omega_pow(e0) == e0
    assert v.H(Z, Z, v.ONE) == p20                                # pairLimit_zero
    assert v.H(p20, Z, v.ONE) == v.phi(2, v.ONE)                  # pairLimit_veblen
    assert v.H(Z, Z, v.nat(2)) == v.phi(2, w)                     # t2_psiW
    assert v.H(v.phi(2, w), Z, v.add(v.ONE, w)) == v.phi(2, v.add(w, v.omega_pow(w)))   # ladder_level2
    assert v.lt(v.add(e0, w), v.eps(v.ONE)) and v.add(w, e0) == e0


def test_level_two_valuation_against_qi():
    import level2 as L
    out, bad = L.facts(8)
    assert out["consistent"] == 1272 and not out["failures"] and not bad
    agree = L.agreement_with_theorem_R_prime(8)
    assert agree["V2 equals the proved rank"] == agree["patterns that are G-sequences"] > 500
    assert agree["of these with V2 >= phi(2,0)"] == agree["other patterns"] > 50
    import veb as v
    assert v.show(L.V2(L.NAMED["PSI2 (second pair limit)"])) == "phi(2,1)"


# ---- Round 3, Track D -------------------------------------------------------------------
def test_stratified_levels():
    import strat_frames as sf
    rows = sf.level_facts(6)
    assert all(all(v for k, v in r.items() if k != "n") for r in rows)
    reach = sf.r1_reach()
    assert reach["w"] == "1" and reach["w^2"] == "2" and reach["w^w"] == "w + 1"


# ---- Round 18, Track A -----------------------------------------------------------------
def test_base_critical_rows():
    import base_rows as br
    facts = br.theorem_R2_facts(8)
    assert facts["closed and commuting"] > 2000 and not facts["failures"]
    sig = {r["k"]: r for r in br.sigma_facts(5, 2)}
    assert sig[1]["end pattern is a unit forest of rank"] == "w^(w)"
    assert sig[2]["end pattern is a unit forest of rank"] == "e_0" and sig[2]["rows"] == 5
    assert sig[3]["rows"] == 6 and sig[3]["end pattern as predicted"]
    assert [t["rank"] for t in sig[3]["fundamental sequence"]] == ["e_0", "e_(e_0)", "e_(e_(e_(e_0)))"]
    assert all(t["TG-sequence"] and t["expansion is the unit forest Q(2^m)"]
               for t in sig[3]["fundamental sequence"])
    assert sig[4]["end pattern as predicted"] and not sig[4]["fundamental sequence"][0]["TG-sequence"]


# ---- Round 4, Track D -------------------------------------------------------------------
def test_twisted_and_ternary():
    import twisted_ternary as tt
    assert tt.twisted(4, 0)["tables (cap 4)"] == 1
    assert all(tt.twisted(N, s)["tables (cap 4)"] == 0 and tt.twisted(N, s)["count complete"]
               for N in (2, 4) for s in range(1, N))
    one = tt.ternary(4, "f(a,b,1) = a+1")
    assert one["tables (cap 40)"] == 1 and one["every map c -> f(a,b,c) is a Laver row"] == 1
    sym = tt.ternary(4, "f(a,b,1) = a+b+1")
    assert sym["tables (cap 40)"] == 37 and sym["count complete"]


# ---- Round 19, Track A -----------------------------------------------------------------
def test_level_two_rules_are_qi_operations():
    import level2_terms as LT
    out, bad = LT.facts(8)
    assert not out["failures"] and not bad
    assert out["rule on the term = operation on the pattern"] == out["placed patterns (<= 8 rows)"] > 5000
    assert out["of these with a generator row"] == 1272


# ---- Round 20, Track A -----------------------------------------------------------------
def test_sigma4_above_phi20():
    import base_rows as br
    rows = br.next_term_facts(4, 2)
    assert all(r["E(0) of the end of Sigma_(k+1) reduces to the end of Sigma_k plus a root"] for r in rows)
    terms = rows[0]["its fundamental sequence"]
    assert [t["rank"] for t in terms] == ["e_0", "e_(e_0)", "e_(e_(e_(e_0)))"] and all(t["TG-sequence"] for t in terms)


def test_recorded_poral_results():
    # the oracle is external (node + a sibling project); this checks the recorded run only
    import json
    path = os.path.join(ROOT, "tracks", "A-reflection-algebra", "results", "poral_patterns.json")
    named = {r["name"]: r for r in json.load(open(path))["named"]}
    assert named["a <1 a*2"]["value"] == "ϑ(Ω₁)" and named["a <1 a*2"]["nodes"] == 3
    assert named["a <1 a*3"]["value"] == "ϑ(Ω₁·2)" and named["a <1 a*3"]["nodes"] == 4
    assert named["a <1 a*4"]["value"] == "ϑ(Ω₁·3)" and named["a <1 b"]["value"] == "ϑ(ϑ₁(1))"
    assert all(r["verified"] for r in named.values())


# ---- Round 21, Track A -----------------------------------------------------------------
def test_operator_valuation_for_transfer_rows():
    import level3 as L3
    out, bad = L3.facts(8)
    assert out["consistent"] == 6623 and not out["failures"] and not bad
    agree = L3.agreement_with_theorem_R2(8)
    assert agree["V3 equals the proved rank"] == agree["patterns that are TG-sequences"] > 3000
    assert agree["of these with V3 >= phi(2,0)"] == agree["other patterns"] > 500
    assert L3.sigma_values(5) == {"Sigma_3": "phi(2,0)", "Sigma_4": "phi(3,0)", "Sigma_5": "phi(4,0)"}
    th = L3.theta_values(4)
    assert list(th.values()) == ["e_(0)", "phi(2,0)", "phi(3,0)", "phi(4,0)"]


# ---- Round 22, Track A -----------------------------------------------------------------
def test_transfer_rules_are_qi_operations():
    import level3_terms as LT
    out, bad = LT.facts(8)
    assert not out["failures"] and not bad
    assert out["rule on the term = operation on the pattern"] == 6623


# ---- Round 23, Track A -----------------------------------------------------------------
def test_named_transfer_terms():
    import level3_terms as LT
    rows = LT.named_terms_check(4)
    assert all(r["theta k is the term of Theta_(k+1)"] for r in rows)
    assert all(r["sigmaEnd k is the term of the end pattern of Sigma_(k+2)"] for r in rows)
    assert all(r["transient steps from Sigma_(k+2)"] == 3 for r in rows)


# ---- Round 24, Track A -----------------------------------------------------------------
def test_placement_bijection():
    import level3_terms as LT
    rows = LT.placement_facts(6)
    for r in rows:
        assert r["Top terms"] == r["sequences that parse"] == r["terms of sequences"]
        assert r["Top terms whose pattern parses back to them"] == r["Top terms"]
        assert r["every term of a sequence is Top"]


# ---- Round 25, Track A -----------------------------------------------------------------
def test_relocation_and_omega_patterns():
    import relocate as R
    for r in R.relocation_facts(6):
        assert r["forests ending in a root"] == r["three transient steps to the predicted pattern"]
    for name, rec in R.omega_facts().items():
        assert rec["end pattern is of limit type"], name
        for t in rec["terms"]:
            assert t["term m is prefix + T^n"] and t["its term is the Lean term"], (name, t)
            assert t.get("value is phi(n, 0)", True), (name, t)
    assert all(R.marker_kid_facts().values())
    for rec in R.beyond_facts().values():
        assert all(rec.values())


# ---- Round 26, Track A -----------------------------------------------------------------
def test_lean_vectors_file_is_current():
    import lean_vectors as LV
    text, n = LV.render()
    assert n == 61
    assert open(LV.OUT).read() == text
    text3, n3 = LV.render3()
    assert n3 == 148
    assert open(LV.OUT3).read() == text3
    text5, n5 = LV.render5()
    assert n5 == 150
    assert open(LV.OUT5).read() == text5


# ---- Round 28, Track A -----------------------------------------------------------------
def test_marker_forests_against_qi():
    import level4 as L4
    f, bad = L4.facts(8, with_k=False)
    assert not bad and not f["failures"]
    assert f["not evaluated (operator with a level depending on its argument)"] == 0
    f, bad = L4.facts(8)
    assert not bad and not f["failures"]
    assert L4.agreement_with_level3(6)["V4 differs from V3"] == 0
    named = L4.named_values()
    assert all(x["check"] == "ok" for x in named.values())
    assert named["tower 3"]["value"] == "phi(phi(phi(w,0),0),0)"
    c9 = L4.relocated(L4.RELOCATED["X- = omega + 1  (LU-A-C9)"])
    assert [t["value"] for t in c9["terms"]] == [
        "phi(w,0)", "phi(phi(w,0),0)", "phi(phi(phi(phi(w,0),0),0),0)"]
    assert all(t["check"] == "ok" for t in c9["terms"])


# ---- Round 30, Track A -----------------------------------------------------------------
def test_marker_forest_rules_are_qi_operations():
    import level4_terms as LT4
    out, bad = LT4.facts(8)
    assert not bad and not out["failures"]
    assert all(LT4.named_terms_check().values())


# ---- Round 31, Track A -----------------------------------------------------------------
def test_marker_forest_placement_bijection():
    import level4_terms as LT4
    for r in LT4.placement_facts(6):
        assert r["Top4 terms"] == r["sequences that parse"] == r["terms of sequences"]
        assert r["Top4 terms whose pattern parses back to them"] == r["Top4 terms"]
        assert r["every term of a sequence is Top4"]


# ---- Round 32, Track A -----------------------------------------------------------------
def test_pending_copy_rule_is_qi_operation():
    import level5_terms as LT5
    out, bad = LT5.facts(8)
    assert not bad and not out["failures"]
    g = LT5.gamma_facts()
    assert g["transient steps"] == 3 and g["its case is limit"]
    assert g["the end pattern is the pattern of (roots, then place of gammaUnit)"]
    for t in g["terms"]:
        assert t["term m is the pattern of 2^m units with the pending marker"]
        assert t["rule check on it"] == "ok"


# ---- Round 34, Track A (lane A-pending, reviewed) ---------------------------------------
def test_scoped_term_rules_reproduce_recorded_results():
    import json, subprocess, sys
    root = ROOT
    out = subprocess.run(
        [sys.executable, "-B", "lanes/astra/A-pending/check_rules.py", "--bound", "9", "--mmax", "2",
         "--deep", "8"], cwd=root, capture_output=True, text=True, check=True).stdout
    got = json.loads(out)
    with open(os.path.join(root, "lanes/astra/A-pending/rules-9.json")) as fh:
        assert got == json.load(fh)
    first = got["first_step_inputs"]
    assert sum(first.values()) == 35389
    assert sum(v for k, v in first.items() if k.startswith("outside")) == 24640


def test_scalar_pending_copy_valuation_is_wrong_outside_u5():
    # A-R34 section 3: the kernel rank of these patterns is Lambda > Gamma_1 (or at least
    # Lambda); the scalar valuation of level4.py stays below Gamma_0 and its one-step check
    # does not notice.
    import level4 as L4, veb2 as v
    q = (("N", 0), ("N", 3), ("C", 3, 4), ("T", 3, 4, 5), ("K", 3, 4, 5, 6))
    two = q + (("K", 3, 4, 5, 6),)
    child = q + (("N", 7),)
    assert v.show(L4.V4(two)) == "phi(w^(2),0)" and L4.check(two) == "ok"
    assert v.show(L4.V4(child)) == "phi(w^(w),0)" and L4.check(child) == "ok"
    assert v.show(L4.V4(q + (("N", 6),))) == "phi(w^(2),0)"


# ---- Round 35, Track A -----------------------------------------------------------------
def test_recorded_poral_census():
    # recorded oracle runs (node + a sibling project); the five-node run is repeated if
    # both are available
    import json, shutil, subprocess
    res = os.path.join(ROOT, "tracks", "A-reflection-algebra", "results")
    c5 = json.load(open(os.path.join(res, "poral_census5.json")))
    c6 = json.load(open(os.path.join(res, "poral_census6.json")))
    assert (c5["tried"], c5["accepted and verified"], c5["distinct ordinals"]) == (5839, 964, 258)
    assert (c6["tried"], c6["accepted and verified"], c6["distinct ordinals"]) == (537055, 24966, 1525)
    by = {(c["pattern"], c["point"]): c for c in c6["census"]}
    val = {c["value"]: c for c in c6["census"]}
    expect = {"P1;0;3;3;3=2.1": ("ϑ(ϑ₁(Ω₁))", 4), "P1;0;4;3;3=2.1;4=2.2": ("ϑ(ϑ₁(Ω₁)·2)", 5),
              "P1;0;4;3;3=2.1;4=2.2.2": ("ϑ(ϑ₁(Ω₁)·3)", 5), "P1;0;4;3;3=2.1;4": ("ϑ(ϑ₁(Ω₁ + 1))", 5),
              "P1;0;5;3;3=2.1;4;5": ("ϑ(ϑ₁(Ω₁ + 2))", 6), "P1;0;5;3;3=2.1;5;5=4.1": ("ϑ(ϑ₁(Ω₁·2))", 6),
              "P1;0;3;3;3=2.1.1": ("ϑ(ϑ₁(ϑ₁(Ω₁)))", 4), "P1;0;3;3;3=2.2": ("ϑ(ϑ₁(Ω₂))", 4)}
    for pat, (value, nodes) in expect.items():
        assert by[(pat, 2)]["value"] == value and by[(pat, 2)]["nodes"] == nodes
    for absent in ("ϑ(ϑ₁(Ω₁) + 1)", "ϑ(ϑ₁(ϑ₁(1)))"):
        assert absent not in val
    order = [c["value"] for c in c6["census"]]
    assert order.index("ϑ(ϑ₁(Ω₁)·3)") < order.index("ϑ(ϑ₁(Ω₁ + 1))") < order.index("ϑ(ϑ₁(Ω₁·2))")
    web = os.path.join(ROOT, "..", "inverse", "samuel-allen-alexander", "poralUI", "web", "engine.js")
    if shutil.which("node") and os.path.exists(web):
        out = subprocess.run(["node", os.path.join(ROOT, "tracks", "A-reflection-algebra", "code",
                                                   "poral_census.mjs"), "5"],
                             capture_output=True, text=True, check=True).stdout
        assert json.loads(out) == c5


# ---- Round 15, Track C -----------------------------------------------------------------
def test_alternating_chains_small_bounds():
    import alternation_search as AS
    r = AS.binary_chains(3, 2, 5, 9, same="prefix")
    runs = r["runs of length >= 4"]
    assert len(runs) == 1 and runs[0]["length"] == 4
    assert runs[0]["numbers"] == [[5, 3], [9, 5], [17, 9], [33, 17]]
    assert max(map(int, r["pairs by longest run"])) == 4
    r = AS.binary_chains(5, 2, 3, 9, same="suffix")
    assert [x["numbers"] for x in r["runs of length >= 4"]] == [[[3, 5], [5, 9], [9, 17], [17, 33]]]
    # exact reachability among mixed suffixes of length <= 3 behind f^k
    xs = list(AS.strs(3, alphabet="ft012"))
    lev, capped = AS.mixed_levels("", "f", xs, 7)
    rep = AS.flow_report(len(xs), lev, list(AS.PATTERNS))
    assert capped == 0 and rep["alternating, 4 levels"] == [0]
    assert rep["alternating, 5 levels"] == [] and rep["alternating, 6 levels"] == [] and rep["+ - - +"] == []
    # the rewriting closure agrees with the T-orbit on binary words
    assert AS.number("01") == 5 and "ft" in AS.reachable("t") and "" in AS.reachable("fffft")


def test_recorded_alternation_searches():
    import json
    res = os.path.join(ROOT, "tracks", "C-collatz", "results")
    L = json.load(open(os.path.join(res, "alternation_levels.json")))
    sub = L["binary subsequences, u = f"]
    assert [x["levels"] for x in sub["subsequences of length >= 4"]] == [[0, 1, 2, 3], [0, 1, 2, 9]]
    assert sub["subsequences of length >= 4"][1]["numbers"] == [[5, 7], [9, 11], [17, 19], [2049, 2051]]
    assert max(map(int, sub["pairs by longest alternating subsequence"])) == 4
    assert L["binary subsequences, other u"]["subsequences of length >= 4"] == []
    by_u = {m["u"]: m for m in L["mixed flows at level subsets"]}
    assert by_u["f"]["level sets with an alternating flow, size 4"] == [[0, 1, 2, 3], [0, 1, 2, 7]]
    assert all(m["level sets with an alternating flow, size 5"] == [] for m in by_u.values())
    assert by_u["ff"]["level sets with an alternating flow, size 4"] == []
    r = L["general dimension 3, residual region"]
    assert len(r["patterns"]) == 29 and r["binary hits"] == [] and r["flows found at"] == []
    assert r["patterns"]["0 1 2 3"] == [1, -1, -1, 1] and r["patterns"]["0 1 3 4"] == [-1, 1, -1, 1]
    assert r["patterns"]["0 2 4 6"] == [-1, 1, -1, 1]
    for name in ("alternation_search.json", "alternation_search_full.json"):
        if not os.path.exists(os.path.join(res, name)):
            continue
        d = json.load(open(os.path.join(res, name)))
        for key in ("binary chains, same prefix", "binary chains, same suffix"):
            assert max(map(int, d[key]["pairs by longest run"])) == 4
            assert len(d[key]["runs of length >= 4"]) == 1
        flows = d["binary flows, same prefix"]["solutions (p, u, first levels)"]
        assert set(flows) == {"alternating, 4 levels"} and flows["alternating, 4 levels"] == [["", "0", [0]]]
        for u, rep in d["binary flows, all prefixes"]["solutions by u (first levels)"].items():
            assert rep == {"alternating, 5 levels": [], "alternating, 6 levels": []}
        for m in d["mixed flows, same prefix"]:
            sol = m["solutions (first levels)"]
            assert sol["alternating, 5 levels"] == [] and sol["alternating, 6 levels"] == []
            assert sol["+ - - +"] == []
            # closures are cut off at 400,000 words; complete for the quick battery and,
            # in the full one, for the blocks f and t
            assert m["searches cut off"] == 0 or (name.endswith("full.json") and m["u"] not in ("f", "t"))
            assert sol["alternating, 4 levels"] == ([0] if (m["p"], m["u"]) == ("", "f") else [])


# ---- Round 36, Track A -----------------------------------------------------------------
def test_single_arc_translation():
    import json, shutil, subprocess
    import bridge_arc as BA
    f = BA.facts()
    assert f["shapes"] == 68 and not f["failures"]
    assert f["rows are the rows of the Lean term"] == f["executed valuation is phi(level, 0)"] == 68
    o = BA.oracle_facts()
    assert o["oracle patterns compared"] == 111 and o["oracle differences"] == 0
    assert o["shapes"] == 69 and not o["mismatches"]
    by = {tuple(r["shape"]): r for r in o["table"]}
    assert by[(0, 0)]["oracle"] == "ϑ(Ω₁)" and by[(0, 0)]["rank"] == "e_(0)" and by[(0, 0)]["rows"] == 6
    assert by[(1,)]["oracle"] == "ϑ(ϑ₁(1))" and by[(1,)]["rank"] == "phi(w,0)"
    assert by[(1, 0)]["rank"] == "phi(w + 1,0)" and by[(2,)]["rank"] == "phi(w^(2),0)"
    assert BA.translate([0, 0, 0]) == ([0], True, [0, 0]) and BA.translate([2, 1]) == ([2, 1], False, [2, 1])
    # E(m) on the rows is the translated fundamental sequence
    import blp as B, level4 as L4
    for es, e, m in (([], 0, 2), ([1], 1, 1), ([2, 0], 2, 2)):
        assert B.E(L4.to_blp(BA.rows(es + [e + 1], False)), m) == L4.to_blp(BA.rows(es + [e] * 2 ** m, False))
    g = BA.gadget_facts()
    assert g["patterns"] == 14 and not g["mismatches"]
    assert BA.gadget_rows(1, []) == (("N", 0), ("N", 3), ("C", 3, 4), ("T", 3, 4, 5), ("K", 3, 4, 5, 6), ("N", 5))
    assert BA.gadget_translate(1, 1) == (1, 0) and BA.gadget_translate(2, 1) == (2, 1)
    res = os.path.join(ROOT, "tracks", "A-reflection-algebra", "results", "poral_single_arc.json")
    web = os.path.join(ROOT, "..", "inverse", "samuel-allen-alexander", "poralUI", "web", "engine.js")
    if shutil.which("node") and os.path.exists(web):
        out = subprocess.run(["node", os.path.join(ROOT, "tracks", "A-reflection-algebra", "code",
                                                   "poral_single_arc.mjs"), "6"],
                             capture_output=True, text=True, check=True).stdout
        assert json.loads(out) == json.load(open(res))


# ---- Round 16, Track C / Round 37, Track A (lanes, reviewed) -----------------------------
def test_dim3_moment_certificate():
    # independent of the lane's scripts: the integer certificate behind dim3_no_strict
    import itertools, json
    edges = [tuple(map(int, e)) for e in
             json.load(open(os.path.join(ROOT, "lanes", "astra", "C-residual", "bit_moments.json")))]

    def orbit(n):
        seen = set()
        while n != 1:
            n = n // 2 if n % 2 == 0 else (3 * n + 1) // 2
            seen.add(n)
        return seen
    assert len(edges) == 93 and all(256 <= a < 512 and 256 <= b < 512 and w > 0 for a, b, w in edges)
    assert all(b in orbit(a) for a, b, _ in edges)
    subsets = [s for r in range(4) for s in itertools.combinations(range(8), r)]
    assert len(subsets) == 93
    for sub in subsets:
        mask = sum(1 << i for i in sub)
        assert (sum(w for a, _, w in edges if a & mask == mask)
                == sum(w for _, b, w in edges if b & mask == mask))
    assert sum(w for *_, w in edges) == 49654641162842149243


def test_lane_a_beyond_checks_reproduce():
    import json, subprocess, sys
    for script, ref in (("test_flat.py", "four-k.json"), ("test_pairs.py", "pairs-32.json")):
        out = subprocess.run([sys.executable, "-B", os.path.join("lanes", "astra", "A-beyond", script)],
                             cwd=ROOT, capture_output=True, text=True, check=True).stdout
        with open(os.path.join(ROOT, "lanes", "astra", "A-beyond", ref)) as fh:
            assert json.loads(out) == json.load(fh)


# ---- Round 17, Track C -----------------------------------------------------------------
def test_degree4_moment_certificate():
    import itertools, json
    d = json.load(open(os.path.join(ROOT, "tracks", "C-collatz", "results", "bit_moments_D4_k10.json")))
    cert = d["certificate"]
    assert d["edges"] == len(cert) == 386 and d["rewrite steps"] == 11612

    def orbit(n):
        seen = set()
        while n != 1:
            n = n // 2 if n % 2 == 0 else (3 * n + 1) // 2
            seen.add(n)
        return seen
    assert all(1024 <= a < 2048 and 1024 <= b < 2048 and w > 0 and b in orbit(a) for a, b, w in cert)
    for r in range(5):
        for sub in itertools.combinations(range(10), r):
            mask = sum(1 << i for i in sub)
            assert (sum(w for a, _, w in cert if a & mask == mask)
                    == sum(w for _, b, w in cert if b & mask == mask))
    lean = open(os.path.join(ROOT, "lean", "LogicUnity", "TrackC", "ProofsBitMoments4.lean")).read()
    assert "theorem no_strict_of_bitDegree4" in lean and "sorry" not in lean


# ---- C0052: hygiene for imported lane files, seven-node oracle record --------------------
def test_lean_sources_have_no_placeholders():
    import re
    base = os.path.join(ROOT, "lean", "LogicUnity")
    bad = []
    for dirpath, _, files in os.walk(base):
        for f in files:
            if f.endswith(".lean"):
                text = open(os.path.join(dirpath, f)).read()
                # strip comments (block and line) before scanning
                text = re.sub(r"/-.*?-/", "", text, flags=re.S)
                text = re.sub(r"--.*", "", text)
                for word in ("sorry", "native_decide", "admit"):
                    if re.search(r"\b" + word + r"\b", text):
                        bad.append((f, word))
                if re.search(r"^\s*axiom\s", text, flags=re.M):
                    bad.append((f, "axiom"))
    assert not bad, bad


def test_lane_modules_are_imported():
    imports = open(os.path.join(ROOT, "lean", "LogicUnity.lean")).read()
    for lane in ("AstraA", "AstraA2", "AstraA3", "AstraA5", "AstraC", "AstraC2", "AstraC5", "OpusA", "OpusA2", "OpusA3", "OpusA4", "OpusA5", "OpusA6", "OpusA7", "OpusC", "OpusC2", "OpusC3", "OpusC4", "OpusC5", "OpusC6", "OpusC7", "OpusC8"):
        d = os.path.join(ROOT, "lean", "LogicUnity", "Lanes", lane)
        for f in os.listdir(d):
            if f.endswith(".lean"):
                assert f"import LogicUnity.Lanes.{lane}.{f[:-5]}" in imports, (lane, f)


def test_recorded_single_arc_seven_nodes():
    import json
    d = json.load(open(os.path.join(ROOT, "tracks", "A-reflection-algebra", "results", "poral_single_arc_7.json")))
    key = "distinct verified single-arc patterns (after the tool's simplification)"
    assert d[key] == 227 and d["equal to the prediction"] == 227 and d["different"] == 0


# ---- Round 18, Track C (lane C-degree5, reviewed) -----------------------------------------
def test_degree5_moment_certificate():
    import itertools, json
    d = json.load(open(os.path.join(ROOT, "lanes", "astra", "C-degree5", "positive_k13_small.json")))
    cert = d["certificate"] if isinstance(d, dict) and "certificate" in d else d
    edges = [(int(e[0]), int(e[1]), int(e[2])) for e in cert]
    k = 13

    def first_return(a):
        n = a
        while n != 1:
            n = n // 2 if n % 2 == 0 else (3 * n + 1) // 2
            if (1 << k) <= n < (2 << k):
                return n
        return None
    assert len(edges) == 2692
    assert all((1 << k) <= a < (2 << k) and w > 0 and first_return(a) == b for a, b, w in edges)
    for r in range(6):
        for sub in itertools.combinations(range(k), r):
            m = sum(1 << i for i in sub)
            assert sum(w for a, _, w in edges if a & m == m) == sum(w for _, b, w in edges if b & m == m)

