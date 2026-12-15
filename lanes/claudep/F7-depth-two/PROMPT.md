# F7: a depth-2 nest has top ≥ ε₁ (Lean + Wilken)

Read `lanes/claudep/RULES.md` first and follow it. Fresh session on a small API balance: read only what you need, stop at the halting condition. Lean only in NEW files `lean/LogicUnity/CrossRepo/RnDepthTwo*.lean`; report to `lanes/claudep/F7-depth-two/REPORT.md`. Edit no existing file. Build only your own modules (from `lean/`, under `timeout`).

## Read first
- `lanes/claudep/F6-nest-lemma/REPORT.md` (all, esp. §4 and §7) and `lean/LogicUnity/CrossRepo/RnNestLemma.lean` (`NestOn`, `nestTop`, `nest_lemma`, `NestIn.reflect`/`lift`, `depthBound_iff`, `epsilon_omega_lt_sibling_one_of_depthBound`): (L₁), hence B(1) > ε_ω, reduces to ε_k ≤ T(k); blocked at k = 1. The shift/block law gives only multiplicative closure; ε₁ needs closure under α ↦ ω^α, which at depth 1 came from the pure-R₁ calculator (tower lengths of <₁-chains).
- How depth 1 got ε₀: `RnSharpTargetBound.lean` header and the A-R1032 files `RnFirstPairWitness{Base,Blocks,}.lean` (ε₀-universality, block laws, `pure_locality`, `block_transfer`), `RnEpsilonLowerBound.lean`, `RnInitialReduct` (R₂ = R₁ below the first pair).
- Wilken digest `tracks/A-reflection-algebra/notes/drafts/I1-WILKEN-LANDMARKS-draft.md` (κ, dp, lh recursions, page refs; PDF in `../inverse/logic-lineages/gunnar-wilken/papers/`). User caution: Wilken has small slips; corroborate printed values two ways; report Lean disagreements as "possible slip or misreading", both sides quoted.

## Task
1. By hand (Wilken's calculus + the pure-R₁ endpoint theory): identify the family P_n of finite patterns with <₂-pairs only at depth 1 whose least tops are cofinal in ε₁, and check that P_(n+1) arises from P_n by one reflect/lift round inside a <₂-pair. Write this down precisely in REPORT.md before formalizing. Do not assume the family is "≤₁-chains ending at a <₂-source" without checking.
2. Formalize: a pattern version of `nest_lemma` (pattern class closed under the needed constructions; F6 §6 notes `RnSerialMinima.coverAbove_reflect_below` and a `Pat2` version of `NestIn.lift`), and the lower bound for P_n — a relativized version of the R₁ core theorem inside a <₂-pair (R₂ agrees with a shifted R₁ structure between suitable walls; use the shift theorems `RnSerialCalibrationShift.shift_iff`, `RnTopPointUnconditional{Shift,}.iso_of_zero`, `RnSharedExactShift.relative_shift`).
3. Conclude ε₁ ≤ T(1); if the argument is uniform, ε_k ≤ T(k) for all k, hence (`epsilon_omega_lt_sibling_one_of_depthBound`) ε_ω < B(1) and ε_ω < σ.

## Halting
Stop at ε₁ ≤ T(1) (or all k), or at the first false/blocked step with everything before it proved; report the precise relativized R₁ statement needed if that is the block. Integrity: no `sorry`, no `native_decide` on universal claims, standard axioms; `#print axioms` for main theorems at the end of each file. Grade every claim Lean / paper / conjecture. REPORT.md: statements, results, build status, axioms, disagreements, single next step. Final message: five-line summary.
