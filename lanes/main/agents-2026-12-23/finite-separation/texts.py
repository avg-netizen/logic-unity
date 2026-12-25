#!/usr/bin/env python3
"""New texts for the pages (finite-separation, 24 December 2026). texts.py: checks that each old text occurs exactly once, writes nothing.
texts.py --apply [KEY...]: writes the pages. For the main thread only."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
EX, RM, KT = 'lanes/main/weak-base/EXPOSITION.md', 'ROADMAP.md', 'lanes/main/agents-2026-12-23/kruskal-text/TEXT.md'
I = [
('row', RM, "N:exact-converse, N:exact-strength, N:ti-bounds]. Open: one sentence for all θ together |",
 "N:exact-converse, N:exact-strength, N:ti-bounds]. **With one more symbol h with two places the finite form is stronger:** ACA₀ with induction for all formulas does not derive it from the form without h, nor from `gfSent` or `ndSent`; Peano arithmetic does not derive the implication either, only the converse (`FinSep.finite_sep`, `infinite_sep`, `finite_sep_pa`) [Lean, no second reader yet; N:finite-separation]. Open: one sentence for all θ together; the form with h compared with the one for tapes |"),
('forms', EX, "[Modules `RoadWeakBaseFiniteEq*.lean`; no second reader yet.]",
 "[Modules `RoadWeakBaseFiniteEq*.lean`; no second reader yet.]\n\n**One more symbol makes the finite form stronger.** Add a symbol h with two places: *for every k there is n such that among any n terms over c, g, h, f, the i-th with at most k + i symbols, an earlier one is embedded in a later one.* This is true, and it implies the form without h, over RCA₀ and in Peano arithmetic. The converse is not derivable in ACA₀, also with induction for all formulas, nor in Peano arithmetic [`FinSep.finite_sep`, `FinSep.finite_sep_pa`]. In ACA₀ with this induction it does not even follow from Kruskal's theorem for the terms without h on infinite sequences [`FinSep.infinite_sep`]. The reason is Gödel's second theorem for the system T of ACA₀ with induction and transfinite induction along the canonical codes, for all formulas. T derives the form without h; RCA₀ derives from the form with h that the coded T has no contradiction [`FinSep.tco_ftm`, `FinSep.fou_tc_prv`]. How the form with h compares with the one for tapes is open. [Modules `RoadWeakBaseFinSep*.lean`; N:finite-separation; no second reader yet.]"),
('indep', EX, "and neither RCA₀ nor ACA₀ derives the finite forms in section 2.",
 "and neither RCA₀ nor ACA₀ derives the finite forms in section 2; nor does ACA₀ derive the finite form for terms with h from the one without h [`FinSep.finite_sep`; no second reader yet]."),
('table', KT, "| ACA₀ + \"E₀ is a well-order\" does not derive \"E is a well-order\" | `SepG.next_not` | no |",
 "| ACA₀ with induction for all formulas does not derive (F) ⟹ the same finite form for the terms of (K₂); RCA₀ derives the converse | `FinSep.finite_sep`, `FinSep.fou_ftm_prv` | no |\n| ACA₀ + \"E₀ is a well-order\" does not derive \"E is a well-order\" | `SepG.next_not` | no |"),
('build', KT, "LogicUnity.CrossRepo.RoadWeakBaseTibCAca`", "LogicUnity.CrossRepo.RoadWeakBaseTibCAca LogicUnity.CrossRepo.RoadWeakBaseFinSepMain`"),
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
