import LogicUnity.CrossRepo.RnSharpSourceBound

/-!
Numerical completion gate for the recovered semantic epsilon-block argument.
The examples keep finite signatures, positive offsets, closed endpoints,
coverability, and proper-pair existence where each theorem requires them.
Every theorem in the task namespace is audited for transitive axioms.
-/

open OriginalProblems.Patterns Ordinal
open LogicUnity.TrackA LogicUnity.CrossRepo
open RnCorrespondenceCap RnFirstPairMinima RnSharpSourceBound

example {n : ℕ} {R S : Rows}
    (hR : presents (· ≤ n) false R) (hN : 1 ≤ n)
    (hS : presents (· ≤ 1) false S) {L τ : Ord}
    (hRoot : R 1 L (L + τ))
    (hNo : ∀ x y, L < y → y ≤ L + τ → ∀ k, 2 ≤ k → k ≤ n → (R k x y ↔ x = y)) :
    ∀ c ≤ τ, ∀ a, 0 < a → (R 1 (L + a) (L + c) ↔ S 1 a c) :=
  interior_first_row_agreement_finite hR hN hS hRoot hNo

example {n : ℕ} {R S : Rows}
    (hR : presents (· ≤ n) false R) (hN : 1 ≤ n)
    (hS : presents (· ≤ 1) false S) {L c : Ord}
    (hLc : L < c) (hRoot : R 1 L c)
    (hNo : ∀ x y, L < y → y ≤ c → ∀ k, 2 ≤ k → k ≤ n → (R k x y ↔ x = y))
    (hC : ∀ p < c, ∃ x < c, p < x ∧ R 1 x c) :
    ∀ p < c - L, ∃ x < c - L, p < x ∧ S 1 x (c - L) :=
  cofinal_predecessors_shift hR hN hS hLc hRoot hNo hC

example {δ c : Ord} (h0 : 0 < c) (hc : c < δ * ω) :
    ∃ p < c, c ≤ p + δ :=
  exists_preceding_block h0 hc

example {c : Ord} (h0 : 0 < c) (hc : c < ε₀ * ω) :
    ¬ ∀ p < c, ∃ x < c, p < x ∧ R1Calculator.PureR1.R1 x c :=
  no_cofinal_pureR1_predecessors_of_lt_epsilon_mul_omega h0 hc

example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {a b : Ord} (hab : a < b) (h : rows 2 a b) :
    ε₀ * ω ≤ a ∧ ε₀ * ω + ω ≤ b :=
  ⟨second_source_ge_epsilon_mul_omega hR hab h,
    second_target_ge_epsilon_mul_omega_add_omega hR hab h⟩

example {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    PairTargetsAbove rows (ε₀ * ω + ω) :=
  pairTargets_epsilon_mul_omega_add_omega hR

example {rows : Rows} {P : Pat2} (hR : presents (· ≤ 2) false rows)
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    leastVal rows P d < ε₀ ∨ ε₀ * ω + ω ≤ leastVal rows P d :=
  epsilon_mul_omega_gap hR hP d hd

example {rows : Rows} {P : Pat2} (hR : presents (· ≤ 2) false rows)
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    ε₀ * ω + ω ≤ leastVal rows P d ↔ ∃ i j, i < j ∧ P.rel 2 i j :=
  high_extent_iff_strictSecond_at_epsilon_mul_omega hR hP d hd

example {rows : Rows} {P : Pat2} (hR : presents (· ≤ 2) false rows)
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) (m : ℕ) :
    leastVal rows P d ≠ ε₀ * ω + (m : Ord) :=
  epsilon_mul_omega_finite_extents_excluded hR hP d hd m

example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (hne : HasStrictSecond rows) :
    ε₀ * ω ≤ firstSource rows ∧ ε₀ * ω + ω ≤ firstTarget rows :=
  ⟨firstSource_ge_epsilon_mul_omega hR hne,
    firstTarget_ge_epsilon_mul_omega_add_omega hR hne⟩

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let prefixes := #[`LogicUnity.CrossRepo.RnSharpSourceBound]
  let required := #[
    `LogicUnity.CrossRepo.RnSharpSourceBound.local_first_from_actual_finite,
    `LogicUnity.CrossRepo.RnSharpSourceBound.local_first_to_actual_finite,
    `LogicUnity.CrossRepo.RnSharpSourceBound.interior_first_row_agreement_finite,
    `LogicUnity.CrossRepo.RnSharpSourceBound.cofinal_predecessors_shift,
    `LogicUnity.CrossRepo.RnSharpSourceBound.exists_preceding_block,
    `LogicUnity.CrossRepo.RnSharpSourceBound.no_cofinal_pureR1_predecessors_of_lt_epsilon_mul_omega,
    `LogicUnity.CrossRepo.RnSharpSourceBound.second_source_ge_epsilon_mul_omega,
    `LogicUnity.CrossRepo.RnSharpSourceBound.second_target_ge_epsilon_mul_omega_add_omega,
    `LogicUnity.CrossRepo.RnSharpSourceBound.pairTargets_epsilon_mul_omega_add_omega,
    `LogicUnity.CrossRepo.RnSharpSourceBound.epsilon_le_epsilon_mul_omega,
    `LogicUnity.CrossRepo.RnSharpSourceBound.epsilon_le_gap_threshold,
    `LogicUnity.CrossRepo.RnSharpSourceBound.epsilon_mul_omega_gap,
    `LogicUnity.CrossRepo.RnSharpSourceBound.high_extent_iff_strictSecond_at_epsilon_mul_omega,
    `LogicUnity.CrossRepo.RnSharpSourceBound.epsilon_mul_omega_finite_extents_excluded,
    `LogicUnity.CrossRepo.RnSharpSourceBound.epsilon_mul_omega_extent_excluded,
    `LogicUnity.CrossRepo.RnSharpSourceBound.firstSource_ge_epsilon_mul_omega,
    `LogicUnity.CrossRepo.RnSharpSourceBound.firstTarget_ge_epsilon_mul_omega_add_omega]
  for name in required do
    match env.find? name with
    | some (.thmInfo _) =>
      let unexpected := (← collectAxioms name).filter (!allowed.contains ·)
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in required theorem {name}: {unexpected}"
    | _ => throwError "Required theorem is missing or is not a theorem: {name}"
  let mut checked : Nat := 0
  for taskPrefix in prefixes do
    let mut namespaceCount : Nat := 0
    for (name, info) in env.constants.toList do
      if taskPrefix.isPrefixOf name then
        if let .axiomInfo _ := info then
          throwError "Unexpected axiom declaration: {name}"
        if let .thmInfo _ := info then
          let unexpected := (← collectAxioms name).filter (!allowed.contains ·)
          unless unexpected.isEmpty do
            throwError "Unexpected axioms in {name}: {unexpected}"
          namespaceCount := namespaceCount + 1
    if namespaceCount = 0 then
      throwError "No theorems found in required task namespace {taskPrefix}"
    logInfo m!"R_n sharp-source audit: {namespaceCount} theorems in {taskPrefix}"
    checked := checked + namespaceCount
  if checked < required.size then
    throwError "The R_n sharp-source audit found fewer theorems than required"
  logInfo m!"R_n sharp-source axiom audit passed for {checked} theorems, including {required.size} required interfaces; allowed axioms: propext, Classical.choice, Quot.sound"
