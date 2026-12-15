import LogicUnity.CrossRepo.RnSharpTargetBound

/-!
Sharp target calibration gate. Typed examples retain minimum-target,
positive-offset, coverability and numerical-witness hypotheses exactly where
needed. All declarations in the task namespace receive transitive axiom audit.
-/

open OriginalProblems.Patterns Ordinal
open LogicUnity.TrackA LogicUnity.CrossRepo
open RnCorrespondenceCap RnFirstPairMinima RnSharpTargetBound RnUnitWrapping

example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {a b : Ord} (hab : a < b) (hpair : rows 2 a b)
    (hT : PairTargetsAbove rows b) : a + ε₀ ≤ b :=
  source_add_epsilon_le_minimal_target hR hab hpair hT

example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {a b : Ord} (hab : a < b) (hpair : rows 2 a b) :
    ε₀ * ω ≤ a ∧ ε₀ * (ω + 1) ≤ b :=
  ⟨RnSharpSourceBound.second_source_ge_epsilon_mul_omega hR hab hpair,
    second_target_ge_epsilon_mul_omega_succ hR hab hpair⟩

example {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    RnTopPoint.LeastPair rows := leastPair_of_presents hR

example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (hne : HasStrictSecond rows) :
    firstSource rows + ε₀ ≤ firstTarget rows ∧ ε₀ * (ω + 1) ≤ firstTarget rows :=
  ⟨firstSource_add_epsilon_le_firstTarget hR hne,
    firstTarget_ge_epsilon_mul_omega_succ hR hne⟩

example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {a b : Ord} (hab : a < b) (hfirst : rows 1 a b)
    (hT : PairTargetsAbove rows b) :
    ∀ c < b - a, ∀ x, 0 < x →
      (rows 1 (a + x) (a + c) ↔ R1Calculator.PureR1.R1 x c) :=
  first_row_tail_before_minimal_target hR hab hfirst hT

example {rows : Rows} {P : Pat2} (hR : presents (· ≤ 2) false rows)
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    leastVal rows P d < ε₀ ∨ ε₀ * (ω + 1) ≤ leastVal rows P d :=
  epsilon_mul_omega_succ_gap hR hP d hd

example {rows : Rows} {P : Pat2} (hR : presents (· ≤ 2) false rows)
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    ε₀ * (ω + 1) ≤ leastVal rows P d ↔ ∃ i j, i < j ∧ P.rel 2 i j :=
  high_extent_iff_strictSecond_at_sharp_target hR hP d hd

example {rows : Rows} {P : Pat2} (hR : presents (· ≤ 2) false rows)
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d)
    {δ : Ord} (hδ : δ < ε₀) : leastVal rows P d ≠ ε₀ * ω + δ :=
  epsilon_mul_omega_tail_extents_excluded hR hP d hd hδ

example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (hpair : rows 2 RnTopPoint.w (RnTopPoint.w + RnTopPoint.e)) :
    firstSource rows = RnTopPoint.w ∧
      firstTarget rows = RnTopPoint.w + RnTopPoint.e :=
  firstPair_eq_of_numerical_witness hR hpair

example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (hpair : rows 2 RnTopPoint.w (RnTopPoint.w + RnTopPoint.e)) (n : ℕ) :
    HasRankU (wrap n pEp) ε₀ ∧ NoEmptyUnit (wrap n pEp) ∧
      leastVal rows (pairWithRoots (n + 1)) (pairTop (n + 1)) =
        RnTopPoint.w + RnTopPoint.e :=
  unit_wrapping_calibration_of_numerical_witness hR hpair n

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let taskPrefix := `LogicUnity.CrossRepo.RnSharpTargetBound
  let required := #[
    `LogicUnity.CrossRepo.RnSharpTargetBound.chainForest_weight,
    `LogicUnity.CrossRepo.RnSharpTargetBound.chainForest_realizes_of_chain,
    `LogicUnity.CrossRepo.RnSharpTargetBound.no_unbounded_pureR1_chains_below_epsilon,
    `LogicUnity.CrossRepo.RnSharpTargetBound.rowOne_chain_all,
    `LogicUnity.CrossRepo.RnSharpTargetBound.first_row_tail_before_minimal_target,
    `LogicUnity.CrossRepo.RnSharpTargetBound.source_add_epsilon_le_minimal_target,
    `LogicUnity.CrossRepo.RnSharpTargetBound.firstSource_add_epsilon_le_firstTarget,
    `LogicUnity.CrossRepo.RnSharpTargetBound.second_target_ge_epsilon_mul_omega_add_epsilon,
    `LogicUnity.CrossRepo.RnSharpTargetBound.second_target_ge_epsilon_mul_omega_succ,
    `LogicUnity.CrossRepo.RnSharpTargetBound.pairTargets_epsilon_mul_omega_succ,
    `LogicUnity.CrossRepo.RnSharpTargetBound.leastPair_of_presents,
    `LogicUnity.CrossRepo.RnSharpTargetBound.firstTarget_ge_epsilon_mul_omega_succ,
    `LogicUnity.CrossRepo.RnSharpTargetBound.firstPair_eq_of_numerical_witness,
    `LogicUnity.CrossRepo.RnSharpTargetBound.unit_wrapping_calibration_of_numerical_witness,
    `LogicUnity.CrossRepo.RnSharpTargetBound.epsilon_le_sharp_target,
    `LogicUnity.CrossRepo.RnSharpTargetBound.epsilon_mul_omega_succ_gap,
    `LogicUnity.CrossRepo.RnSharpTargetBound.high_extent_iff_strictSecond_at_sharp_target,
    `LogicUnity.CrossRepo.RnSharpTargetBound.epsilon_mul_omega_tail_extents_excluded]
  for name in required do
    match env.find? name with
    | some (.thmInfo _) =>
      let unexpected := (← collectAxioms name).filter (!allowed.contains ·)
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in required theorem {name}: {unexpected}"
    | _ => throwError "Required theorem is missing or is not a theorem: {name}"
  let mut checked : Nat := 0
  for (name, info) in env.constants.toList do
    if taskPrefix.isPrefixOf name then
      if let .axiomInfo _ := info then
        throwError "Unexpected axiom declaration: {name}"
      if let .thmInfo _ := info then
        let unexpected := (← collectAxioms name).filter (!allowed.contains ·)
        unless unexpected.isEmpty do
          throwError "Unexpected axioms in {name}: {unexpected}"
        checked := checked + 1
  if checked < required.size then
    throwError "The sharp-target audit found fewer theorems than required"
  logInfo m!"R_n sharp-target axiom audit passed for {checked} theorems, including {required.size} required interfaces and 10 typed examples; allowed axioms: propext, Classical.choice, Quot.sound"
