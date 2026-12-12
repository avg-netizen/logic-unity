Read `lanes/claudep/RULES.md` first and follow it.

# Task: formalize LU-C-L5 in general (Track C)

You are in `projects/logic-unity`. Statement (a hand proof exists, no Lean): for a natural `(d+1)×(d+1)` matrix `A` with `A 0 0 ≥ 1` and last row `e_d`, `A^(n+c) ≥ A^n` entrywise for all `n ≥ d − 1`, where `c = lcm(1..d−1)`. It is the last hand-only lemma under Theorem N (LU-C-T7).

Read only: the LU-C-L5 entry in `CONJECTURES.md` (find it with Grep) and whatever it cites for the hand proof; the "Single next step" paragraph of `lanes/claudep/U-tracks/REPORT.md` (proof idea: a weight-nondecreasing injection on walks — insert `c` loops at the first visit to state 0, or at the absorbing last state, or repeat the first closed cycle `c/ℓ` times when the walk stays in the `d − 1` middle states); and the existing special cases of L5 in Lean (Grep for `L5` and for the theorem names the entry mentions under `lean/LogicUnity/TrackC` and `lean/LogicUnity/Lanes`). Check the exact hypotheses against the entry before proving; if the entry's statement differs from the one above, the entry wins.

Write new Lean in `lean/LogicUnity/Lanes/FableC1/` (a new file; do not edit `Characters.lean` or any existing file). You may choose a formulation that avoids walks (for example an induction on powers using the block structure) if it proves the same statement.

Stop rule: stop after the theorem compiles, or after one serious attempt that ends in an exact obstacle (state the failing lemma). Write `lanes/claudep/U2-L5/REPORT.md` with the exact statement, build command and axioms, the text change for the LU-C-L5 and LU-C-T7 entries, and the single next step.
