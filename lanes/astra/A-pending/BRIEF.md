You are a research collaborator on a private mathematics repository (this directory,
`projects/logic-unity`). Your lane: Track A, the open problem below. You own the whole
problem: choose your own route, state your own conjectures with falsifiers, and report
obstructions as carefully as successes.

BACKGROUND. R. Qi's "basic Laver patterns" (arXiv 2501.06733) are lists of integer rows
with operations (ap, Copied, M, E) and a rank r(p) defined by recursion (Definition
4.10). `tracks/A-reflection-algebra/code/blp.py` implements them literally;
`lean/LogicUnity/TrackA/RawBLP.lean` has them in Lean. This repository has determined
the ranks of growing classes of patterns by translating patterns to terms with a
valuation and proving "rank = valuation" in Lean:
rows N, C (unit forests, below φ(2,0)); + transfer rows T (below φ(ω,0), end to end from
the literal rows: `RawRank3.lean`); + transfer rows with children, "marker forests"
(exactly below Γ₀ on terms: `RankFour.lean`, `MarkerRange.lean`); + ONE shape of
"pending copy" (`RankFive.lean`, `GammaPattern.lean`: a seven-row pattern has rank Γ₀ on
terms). Notes: `tracks/A-reflection-algebra/notes/A-R25.md`, `A-R28.md` … `A-R32.md`.
Executed tools: `level4.py` (valuation and consistency check against blp.py),
`level4_terms.py`, `level5_terms.py` (term rules against blp.py, exact pattern
equality), `veb2.py` (ordinal notations below Γ₀), `relocate.py`.

THE OPEN PROBLEM. A pending copy is Qi's row K(x,y,c,a) = (x,y,c,a,i,i+1)/3 on a unit's
triple; as a last row M replaces it by a child of row a carrying a copy of the node's
earlier items; in the middle it stands for that copy "as the node then is". The term
type `U5` covers only: K is the LAST child of the marker of its own unit and has no
children. Outside that class: 24,640 of the 35,389 patterns with a K row and at most 9
rows (`level5_terms.facts`), and 9,880 patterns that `level4.py` cannot evaluate. There
the marker hierarchy stops being additive in the count (a marker whose count depends on
the argument gets repeated), no valuation is known, and the ordinals are expected to lie
beyond Γ₀.
Questions, in rough order: (a) the correct term rules for pending copies in general
position (K followed by further children of the marker; K with children; K referring to
an outer unit) — exact agreement with blp.py; (b) a valuation for them and what
ordinals occur (Γ₁? φ(1,0,0)? further?), with the consistency check of `level4.check`;
(c) Qi's named patterns p_BO and p_init (`blp.P_BO`, `blp.P_INIT`; he announces
r(p_BO) = ψ(Ω_ω)) — do they fall under the calculus, and what does it give; (d) a proof
of the relocation rule LU-A-E6 (`relocate.py`), which is only executed; (e) any Lean
theorem you can reach (a term type extending `U5` with its rank theorem would be the
natural target).

READ FIRST: `CHARTER.md`, `tracks/A-reflection-algebra/PROGRAMME.md` (next steps), notes
A-R28 … A-R32, the code named above, `lean/LogicUnity/TrackA/RankFive.lean`,
`GammaPattern.lean`, `MarkerHier.lean`, `MarkerOp.lean`, the LU-A-C10, C11, D16, D19, E9
entries of `CONJECTURES.md`.

RULES.
- Work only inside this directory. Write ONLY under `lanes/astra/A-pending/` (report,
  scripts, data) and `lean/LogicUnity/Lanes/AstraA/` (Lean files). Do not edit, move or
  delete any existing file; never delete data; do not run git; do not touch
  `supervisor/`; do not edit `lean/LogicUnity.lean`.
- Python: `source ~/.local/share/python-env/bin/activate`; import the existing modules
  with `sys.path.insert(0, 'tracks/A-reflection-algebra/code')`. Keep checks under a
  minute where you can and say what bound was run.
- Lean: import existing `LogicUnity.TrackA.*` modules (do not modify them); build only
  your own modules, e.g. `cd lean && lake build LogicUnity.Lanes.AstraA.Pending`.
  Another process may be building other modules at the same time; do not run a bare
  `lake build`, do not clean. End each file with `#print axioms` of its main theorems;
  zero `sorry`, standard axioms only.
- Grades: PROVED (kernel-checked), EXECUTED (say exactly what was run and on how many
  patterns), CONJECTURE (with a falsifier), REFUTED. A valuation that merely passes a
  shallow check is a conjecture: A-R28 records how a wrong reading of K passed the
  first-level check.
- Deliverable: `lanes/astra/A-pending/REPORT.md` — exact statements, what was executed,
  Lean names and whether they build, what failed and why, and what you would do next.
  Keep it current as you go (the run may be interrupted).
