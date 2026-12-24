#!/usr/bin/env python3
"""New texts for the pages (finite-strength, 24 December 2026). texts.py: checks that each old text occurs exactly once, writes nothing.
texts.py --apply [KEY...]: writes the pages. For the main thread only."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
EX, RM = 'lanes/main/weak-base/EXPOSITION.md', 'ROADMAP.md'
I = [
('row', RM, "[Lean, no second reader yet; N:finite-equivalence]; from terms to tapes: open |",
 "[Lean, no second reader yet; N:finite-equivalence]; from terms to tapes: open. More than freedom from contradiction: RCA₀ derives from the form for terms that each sentence ∃x θ, θ bounded, that is derivable in the coded Peano arithmetic PAT is true, also with a parameter (`fnd_sound`, `fnd_rfn`) [Lean, no second reader yet; N:finite-strength]. The expected exact strength is 1-consistency of ACA₀ with \"the codes below c are a well-order\" for each code c; not in Lean |"),
('short', EX, "[Modules `RoadWeakBaseFiniteEq*.lean`; no second reader yet.]",
 "[Modules `RoadWeakBaseFiniteEq*.lean`; no second reader yet.]\n\n**More than freedom from contradiction.** Let θ be a formula with bounded quantifiers only and without set variables. RCA₀ derives from the finite statement on terms, or on codes: if ∃x θ has a derivation in the coded Peano arithmetic PAT, then ∃x θ is true [`Sound.fnd_sound`, `Sound.ftm_sound`]. The same holds for ∀y ∃x θ [`Sound.fnd_sound_all`], and with a parameter: for all y, if ∃x θ(x, y) with the numeral of y has a derivation, then ∃x θ(x, y) [`Sound.fnd_rfn`]. This is one theorem for each θ, not one sentence for all θ. The proof is the old reduction: if ∃x θ is false, each step has a premise that again consists of false formulas, so the notations descend for ever. By the theorem of Friedman and Smith quoted above, the finite statement should be equivalent to the same property (1-consistency) of a much stronger system: ACA₀ together with \"the codes below c are a well-order\" for each code c. That is not proved here; a proof by hand of the easy direction, from this property to the finite statement, is in N:finite-strength. [Modules `RoadWeakBaseSound*.lean`; no second reader yet.]"),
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
