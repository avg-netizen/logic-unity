#!/usr/bin/env python3
"""New texts for the pages (finite-equivalence, 24 December 2026). texts.py: checks that each old text occurs exactly once, writes nothing.
texts.py --apply [KEY...]: writes the pages. For the main thread only."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
EX, RM = 'lanes/main/weak-base/EXPOSITION.md', 'ROADMAP.md'
I = [
('target', RM, "conditions D1, D3 and the fixed point of Gödel's second theorem are missing |",
 "conditions D1, D3 and the fixed point of Gödel's second theorem are missing. The two finite forms compared: the one for tapes implies the one for terms, and the one for terms is equivalent over RCA₀ to a finite form for descents of canonical codes, all with the bound k + i (`flm_ftm_prv`, `ftm_fnd_iff_prv`) [Lean, no second reader yet; N:finite-equivalence]; from terms to tapes: open |"),
('short', EX, "[Modules `RoadWeakBaseFiniteTerms*.lean`.]",
 "[Modules `RoadWeakBaseFiniteTerms*.lean`.]\n\n**The two finite forms compared.** *For every k there is n such that no sequence of n canonical codes descends in which the code number i has at most k + i rows.* RCA₀ derives that this is equivalent to the finite form for terms [`Feq.ftm_fnd_iff_prv`], and that both follow from the finite form for tapes [`Feq.flm_fnd_prv`, `Feq.flm_ftm_prv`]. The codes that belong to a bad sequence of terms grow faster than k + i, but a descent of that speed can be slowed down to k + i. Whether the form for terms implies the one for tapes is open. That finite forms of this kind for a well-partial-order and for its ordinal notations are equivalent over ACA₀ is a theorem of Friedman and Smith (Theorem 2.1 in Lee, J. Korean Math. Soc. 51, 2014); here the proof is direct, in RCA₀, for these terms and codes. [Modules `RoadWeakBaseFiniteEq*.lean`; no second reader yet.]"),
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
