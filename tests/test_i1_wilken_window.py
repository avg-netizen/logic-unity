"""Regression tests for the executable L(1) extended-window example.

Infinite coverage and rank use the source argument, not this census.
"""
from importlib import util
from itertools import product
from pathlib import Path
import sys

_CODE = Path(__file__).resolve().parents[1] / "tracks/A-reflection-algebra/code/i1_wilken_window.py"
_spec = util.spec_from_file_location("i1_wilken_window", _CODE)
w = util.module_from_spec(_spec)
sys.modules[_spec.name] = w
_spec.loader.exec_module(w)


def test_cnf_absorption_and_epsilon_fixed_points():
    two = w.add(w.ONE, w.ONE)
    omega = w.omega_pow(w.ONE)
    assert w.compare(w.ONE, two) < 0
    assert w.compare(two, omega) < 0
    assert w.add(two, omega) == omega
    assert w.add(omega, two) != omega
    eps0 = w.theta(w.ZERO)
    assert w.omega_pow(eps0) == eps0
    assert w.omega_pow(w.OMEGA1) == w.OMEGA1
    assert w.compare(w.BIG_VEBLEN_ARG, w.OMEGA1) > 0


def test_theta_comparison_is_not_argument_monotone():
    # Smaller argument, but larger epsilon support. This exercises the
    # second disjunct of 4.5(f) as well as the failure of the first.
    left, right = w.A, w.OMEGA1
    assert w.compare(left, right) < 0
    assert w.compare(w.support(left), w.theta(right)) > 0
    assert w.compare(w.theta(left), w.theta(right)) > 0
    assert w.compare(w.theta(right), w.theta(left)) < 0


def test_order_over_mixed_terms_and_support():
    values = {w.A, w.OMEGA1, w.theta(w.A), *w.SEED}
    for n in range(1, 6):
        values.update(w.expressions(n))
    ordered = sorted(values, key=w.order_key)
    for i, a in enumerate(ordered):
        assert w.compare(a, a) == 0
        assert all(w.compare(a, b) == -1 and w.compare(b, a) == 1 for b in ordered[i + 1 :])
        if a.tag == "theta":
            assert w.compare(w.support(a.children[0]), a) < 0


def test_seed_checks_both_arcs_and_negative_cap():
    for i, j in product(range(6), repeat=2):
        expected = i == j or (i in (1, 3) and i < j <= 4)
        assert w.seed_row_one(w.SEED[i], w.SEED[j]) == expected
    assert w.long_one_seed_index() == 1
    assert w.add(w.PARTNER, w.DOUBLE) == w.CAP
    assert not w.seed_row_one(w.A, w.AFTER_CAP)
    assert not w.seed_row_one(w.PARTNER, w.AFTER_CAP)
    try:
        w.seed_row_one(w.ONE, w.A)
    except ValueError:
        pass
    else:
        raise AssertionError("an uncertified row was accepted")


def test_coherent_composition_and_actual_completion():
    assert w.window(0) == w.SEED
    assert w.complete(0, 0, 8) is None
    assert 100 < w.relocate(0, 1, 8)
    for n, m, k in product(range(5), repeat=3):
        if n + m + k > 8:
            continue
        for i, code in enumerate(w.window(n)):
            side = w.relocate(n, i, m)
            dest = w.relocate(n, i, m + k)
            assert w.window(n + m + k)[dest] == code
            assert w.relocate(n + m, side, k) == dest
        for code in w.SEED[1:]:
            j = w.window(n).index(code)
            w1, prev = w.complete(n, j, m)
            assert w1 == n + m
            closer = w.window(w1)
            assert closer[prev + 1] == code
            assert w.compare(closer[prev], code) < 0


def test_big_veblen_staircase_has_strict_growth_and_absorption():
    assert w.staircase(0) == w.theta(w.ZERO)
    for n in range(8):
        a, b = w.staircase(n), w.staircase(n + 1)
        assert w.support(b.children[0]) == a
        assert w.compare(a, b) < 0
        assert w.compare(b, w.A) < 0
        assert w.add(a, b) == b


def test_earlier_parameter_diagrams_are_sorted_and_countable():
    for n in range(8):
        r, a, d, b, c, above = w.staircase_diagram(n)
        points = (r, a, d, b, c, above)
        assert r == w.staircase(n) and a == w.staircase(n + 1)
        assert tuple(sorted(set(points), key=w.order_key)) == points
        assert w.compare(above, w.OMEGA1) < 0
        assert w.add(a, r) == d
        assert w.add(b, d) == c


def test_full_signed_staircase_chart_preserves_old_rows():
    for n in range(5):
        stage = w.staircase_chart(n)
        later = w.staircase_chart(n + 1)
        assert len(stage) == 5 + 5 * n
        assert tuple(sorted(set(later), key=w.order_key)) == later
        assert later[:len(stage)] == stage
        for x, y in product(stage, repeat=2):
            assert w.staircase_row_one(n, x, y) == w.staircase_row_one(n + 1, x, y)
        for x in stage:
            assert not any(w.staircase_row_one(n + 1, x, t) for t in later[len(stage):])
        assert w.staircase_row_one(n + 1, later[2], later[3])
        assert not w.staircase_row_one(n + 1, later[2], later[4])
        for step in range(n + 1):
            r, a, d, b, c, nxt = w.staircase_diagram(step)
            assert r in later and w.add(a, r) == d and w.add(b, d) == c
            assert w.staircase_row_one(n + 1, a, c)
            assert w.staircase_row_one(n + 1, b, c)
            assert not w.staircase_row_one(n + 1, a, nxt)
            assert not w.staircase_row_one(n + 1, b, nxt)
