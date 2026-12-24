#!/usr/bin/env python3
"""New texts for the pages (finite-terms, 24 December 2026). texts.py: checks that each old text occurs exactly once, writes nothing.
texts.py --apply [KEY...]: writes the pages. For the main thread only."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
EX, RM = 'lanes/main/weak-base/EXPOSITION.md', 'ROADMAP.md'
I = [
('target', RM, "| 9. The finite form and the system with set variables | done: over RCA₀ the finite form with k + i rows excludes a contradiction in that system too (`flmAr_u2_prv`; N:finite-sets) |",
 "| 9. The finite form and the system with set variables | done: over RCA₀ the finite form with k + i rows excludes a contradiction in that system too (`flmAr_u2_prv`; N:finite-sets); the same with terms in place of tapes, over a constant and symbols with one and three places (`ftm_u2_prv`; N:finite-terms), and for Peano arithmetic with one constant and one symbol with three places (`ftc_pa_prv`) |"),
('short', EX, "**What is not claimed.**\n\n- No bound for n, and nothing about how fast n grows with k.",
 "**The same without tapes.** *For every k there is n such that among any n terms t₀, …, tₙ₋₁ over a constant c, a symbol g with one place and a symbol f with three places, where tᵢ has at most k + i symbols, an earlier one is embedded in a later one.* RCA₀ derives that this, too, implies that the system with variables for sets does not derive ⊥ [`Ftm.ftm_u2_prv`]; for the usual Peano arithmetic the terms over c and f are enough [`Ftm.ftc_pa_prv`]. It is true [`Ftm.ftm_nat`], and it is a special case of a finite form of Kruskal's theorem due to Friedman (Theorem 5.1 in Gallier's survey); what is added here is the proof in RCA₀ for these few symbols, checked by machine. [Modules `RoadWeakBaseFiniteTerms*.lean`.]\n\n**What is not claimed.**\n\n- No bound for n, and nothing about how fast n grows with k."),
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
