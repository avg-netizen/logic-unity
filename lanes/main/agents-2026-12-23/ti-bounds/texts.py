#!/usr/bin/env python3
"""New texts for the pages (ti-bounds, 24 December 2026). texts.py: checks that each old text occurs exactly once, writes nothing.
texts.py --apply [KEY...]: writes the pages. For the main thread only."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
EX, RM = 'lanes/main/weak-base/EXPOSITION.md', 'ROADMAP.md'
I = [
('row', RM, "(`fnd_sound`, `fnd_rfn`) [Lean, no second reader yet; N:finite-strength]. The expected",
 "(`fnd_sound`, `fnd_rfn`) [Lean, no second reader yet; N:finite-strength]. **The same one step up**, for ACA₀ with induction for all formulas and transfinite induction along each fixed notation below φ(1,0,0,0): this theory does not derive the finite forms for terms, for descents of codes, for tapes (`tix_finite`), and RCA₀ derives from each of them that its coded system S + TI has no contradiction, from the first two also that the sentences ∃x θ derivable there are true (`ftm_ti_prv`, `Ram.Tib.fnd_rfn`) [Lean, no second reader yet; N:ti-bounds, N:godel-ti]. The expected"),
('between', EX, "For the finite forms this is not proved. The system says more",
 "Nor does it derive the finite forms: for terms over c, g, f with at most k + i symbols, for descents of canonical tapes and for tapes with at most k + i rows [`Ram.Tib.tix_finite`], because RCA₀ derives from each of them that the coded system has no contradiction [`Ram.Tib.ftm_ti_prv`]. From the first two RCA₀ derives more: a sentence ∃x θ, θ with bounded quantifiers only and without set variables, is true if the coded system derives it [`Ram.Tib.fnd_sound`, `Ram.Tib.fnd_rfn`; N:ti-bounds]. The system says more"),
('indep', EX, "with transfinite induction along each fixed notation below φ(1,0,0,0) [`Ram.Unp.tix_nd`; no second reader yet].",
 "with transfinite induction along each fixed notation below φ(1,0,0,0); it derives neither this nor the finite forms [`Ram.Unp.tix_nd`, `Ram.Tib.tix_finite`; no second reader yet]."),
]
ap = '--apply' in sys.argv; keys = [a for a in sys.argv[1:] if a != '--apply']; bad = 0; P = {}
for k, f, o, n in I:
    if keys and k not in keys: continue
    s = P.get(f) or (R / f).read_text(); c = s.count(o)
    print('ok ' if c == 1 else 'BAD', k, f, c); bad += c != 1
    P[f] = s.replace(o, n) if c == 1 else s
if ap and not bad:
    for f, s in P.items(): (R / f).write_text(s)
sys.exit(bad > 0)
