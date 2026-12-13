"""Independent arithmetic, signed-window and comparison controls."""
from importlib import util
from itertools import islice, product
from pathlib import Path
import random
import sys
import unittest

MODULE = Path(__file__).resolve().parents[1] / "tracks/A-reflection-algebra/code/i1_collapsing_supplier.py"
SPEC = util.spec_from_file_location("i1_collapsing_supplier", MODULE)
assert SPEC is not None and SPEC.loader is not None
m = util.module_from_spec(SPEC)
sys.modules[SPEC.name] = m
SPEC.loader.exec_module(m)


class SupplierTest(unittest.TestCase):
    def test_domains_and_roundtrip(self):
        with self.assertRaises(ValueError):
            m.theta(0, m.theta(2))
        with self.assertRaises(ValueError):
            m.signed_window([m.OMEGA_1])
        for a in (*m.seed(), *(m.mu_approx(i) for i in range(16))):
            self.assertTrue(m.valid(a))
            self.assertEqual(m.parse(m.render(a)), a)

    def test_argument_order_is_not_collapse_order(self):
        omega = m.theta(0, m.ONE)
        eps = m.mu_approx(1)
        self.assertLess(m.compare(eps, m.OMEGA_1), 0)
        self.assertLess(m.compare(eps, m.theta(0, eps)), 0)
        self.assertEqual(m.add(omega, eps), eps)
        self.assertNotEqual(m.add(eps, omega), eps)

    def test_long_partner_with_negative_boundary(self):
        a = m.BIG_VEBLEN
        self.assertEqual(a, m.parse("t0(t1(t1(t1(0))))"))
        b = m.omega_power(m.omega_power(m.add(a, a)))
        c = m.add(b, m.add(a, a))
        self.assertEqual(m.reach(a), c)
        self.assertEqual(m.reach(b), c)
        for x in (a, b):
            self.assertTrue(m.row_one(x, c))
            self.assertFalse(m.row_one(x, m.add(c, m.ONE)))

    def test_howard_and_later_towers(self):
        a = m.HOWARD
        self.assertEqual(a, m.parse("t0(t1(t2(0)))"))
        b = m.theta(0, m.add(m.OMEGA_1, a))
        self.assertEqual(m.reach(a), m.add(b, b))
        self.assertEqual(m.reach(b), m.add(b, b))
        self.assertFalse(m.row_one(a, m.add(m.add(b, b), m.ONE)))
        self.assertLess(m.compare(m.BIG_VEBLEN, a), 0)
        for i in range(2, 13):
            a, b = m.mu_approx(i), m.mu_approx(i + 1)
            self.assertLess(m.compare(a, m.reach(a)), 0)
            self.assertLess(m.compare(m.reach(a), b), 0)
            self.assertFalse(m.row_one(a, b))

    def test_composed_earlier_partner_staircase(self):
        # Independent source-backed exact signed diagrams, A-R275.
        rho = m.mu_approx(1)
        for _ in range(7):
            a = m.theta(0, m.omega_power(m.omega_power(m.add(m.OMEGA_1, rho))))
            d = m.add(a, rho)
            b = m.omega_power(m.omega_power(d))
            c = m.add(b, d)
            self.assertLess(m.compare(rho, a), 0)
            self.assertLess(m.compare(a, m.BIG_VEBLEN), 0)
            self.assertEqual(m.reach(a), c)
            self.assertEqual(m.reach(b), c)
            self.assertFalse(m.row_one(a, m.add(c, m.ONE)))
            rho = a

    def test_non_epsilon_cap_independent_formula(self):
        for x in islice(m.core_codes(), 6000):
            if len(x) != 1 or x == m.ONE or m.is_epsilon(x[0]):
                continue
            exponent = m._exponent(x[0])
            self.assertTrue(exponent)
            self.assertEqual(m.omega_power(exponent), x)
            self.assertEqual(m.reach(x), m.add(x, m._exponent(exponent[-1])))

    def test_deep_generated_codes_and_cap_nesting(self):
        rnd = random.Random(109861)

        def code(limit, depth):
            if not depth or rnd.random() < .19:
                return m.ZERO
            out = m.ZERO
            for _ in range(rnd.randrange(1, 4)):
                j = rnd.randrange(limit + 1)
                out = m.add(out, m.theta(j, code(j + 1, depth - 1)))
            return out

        cs = tuple(dict.fromkeys((*m.seed(), *(code(0, 8) for _ in range(180)))))
        caps = tuple(m.reach(a) for a in cs)
        choices = cs + caps
        for a, c in zip(cs, caps):
            self.assertTrue(m.valid(c))
            self.assertFalse(m.row_one(a, m.add(c, m.ONE)))
            for b in choices:
                self.assertEqual(m.compare(a,b), -m.compare(b,a))
                if m.row_one(a, b):
                    self.assertLessEqual(m.compare(m.reach(b), c), 0)

    def test_relocation_preserves_every_bit(self):
        n, k = 13, 46
        small, big = m.signed_window(m.window(n)), m.signed_window(m.window(k))
        slots = [m.relocate(n, i, k) for i in range(len(m.window(n)))]
        for i, j in product(range(len(slots)), repeat=2):
            self.assertEqual(small["zero"][i], big["zero"][slots[i]])
            for key in ("order", "first_row"):
                self.assertEqual(small[key][i][j], big[key][slots[i]][slots[j]])
            for a in range(len(slots)):
                self.assertEqual(small["addition"][i][j][a], big["addition"][slots[i]][slots[j]][slots[a]])


if __name__ == "__main__":
    unittest.main()
