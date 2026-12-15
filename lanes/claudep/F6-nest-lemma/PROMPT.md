# F6: the nest lemma, toward B(1) > ε_ω and σ = ε_{ω^ω} (Lean)

Read `lanes/claudep/RULES.md` first and follow it. Fresh session on a small API balance: read only what you need, stop at the halting condition. Lean only in NEW files `lean/LogicUnity/CrossRepo/RnNest*.lean`; report to `lanes/claudep/F6-nest-lemma/REPORT.md`. Edit no existing file. Build only your own modules (from `lean/`, under `timeout`).

## Read first
- `lanes/claudep/F4-sigma/REPORT.md` §3, §5, §7 and `tracks/A-reflection-algebra/notes/A-R1065.md`: σ = sup_n B(n); hand candidate σ = ε_{ω^ω}, B(n) = ε_{ω^n}·(ω+1)+n; `RnSigmaExactLower.iterationSup_eq_iSup_of_landmarks` reduces exactness to upper witnesses (U_n) and the exclusion (L_n): for r < c < b with c <₂ b and r, c ≤₁ b+n, ε_{ω^n} ≤ b.
- `lean/LogicUnity/CrossRepo/RnWilkenLandmarksSibling.lean` (triple criterion, `iterationSup_le_iff`) and `RnWilkenLandmarks.lean` (κ_{ε₀} = ε₀, lh(ε₀) = ε₀·(ω+1)).
- The technique to imitate: grep for `exists_rowOne_pair_above_of_rowTwo` (Σ₁-reflect / Π₂-lift) and the hard-wall shift (`RnSerialCalibrationShift.shift_iff`, `RnTopPointUnconditional{Shift,}.iso_of_zero`, `RnAnFamilyLaws.ge_mul_omega`, `RnSharedExactShift.relative_shift`), κ-index law (`RnKappaIndex{,Value}.lean`).
- Wilken digest: `tracks/A-reflection-algebra/notes/drafts/I1-WILKEN-LANDMARKS-draft.md`. User caution: Wilken has occasional small slips; corroborate printed values two ways; report Lean disagreements as "possible slip or misreading", both sides quoted.

## Task
1. **Nest lemma** (no ordinal arithmetic): if c <₂ b and c ≤₁ b+1, then for every k there are <₂-pairs nested to depth k below c (pairs c_1 <₂ b_1, …, with c_{i+1} < c_i < b_i < b_{i+1}-type nesting as you define it — state it precisely).
2. **Depth bound:** a depth-k nest has top ≥ ε_{k−1} (or the correct ε-landmark you derive), by induction using the hard-wall shift and the first-pair results (A-R1032 `firstPair_eq_of_presents`).
3. Hence (L₁): B(1) > ε_ω (or ≥ ε_ω·(ω+1)+1), ruling out σ = ε_ω in Lean, and as much of (L_n) as reachable.

## Halting
Stop after 3, or at the first false/blocked step with everything before it proved. Integrity: no `sorry`, no `native_decide` on universal claims, standard axioms; `#print axioms` for main theorems at the end of each file. Grade every claim Lean / paper / conjecture. REPORT.md: statements, results, build status, axioms, disagreements, single next step. Final message: five-line summary.
