#!/usr/bin/env python3
"""Suggested page texts of cover-order-matrices. texts.py: checks that each old text occurs exactly once. texts.py --apply: writes the pages. For the main thread only."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OLD = "(`gap_two`, `gap_three` [Lean], N:walls3-matrices)."
NEW = OLD + " A standard matrix covered by another one is not larger (`covOrd` [Lean], by the values); for N = 2 there is a proof by finite combinatorics without ordinals (`covOrd_two` [Lean]), so Carlson's theorem on patterns of order 2 gives the well-order of the two-row matrices (`no_descent` [Lean], his theorem as hypothesis; N:cover-order-matrices). For N ≥ 3 a proof without ordinals is open."
for f in ('ROADMAP.md', 'ROADMAP-DETAILS.md'):
    t = (R / f).read_text(); n = t.count(OLD); print(f, n)
    if '--apply' in sys.argv:
        assert n == 1; (R / f).write_text(t.replace(OLD, NEW))
