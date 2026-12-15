import LogicUnity.CrossRepo.RnFirstPairIntegration
import Lean

open OriginalProblems.Patterns Ordinal R1Calculator
open Proofs.N61
open LogicUnity.CrossRepo
open RnFirstPairMinima RnEffectivePairTail
open RnFirstPairIntegration

example {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    rows 2 (ε₀ * ω) (ε₀ * ω + ε₀) :=
  RnFirstPairWitness.firstPair_witness_of_presents' hR

example {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    firstSource rows = ε₀ * ω :=
  RnFirstPairWitness.firstSource_eq_epsilon_mul_omega hR

example {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    firstTarget rows = ε₀ * (ω + 1) :=
  RnFirstPairWitness.firstTarget_eq_epsilon_mul_omega_succ hR

example {rows : Rows} (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    LogicUnity.TrackA.HasRankU (RnUnitWrapping.wrap n LogicUnity.TrackA.pEp) ε₀ ∧
      RnUnitWrapping.NoEmptyUnit (RnUnitWrapping.wrap n LogicUnity.TrackA.pEp) ∧
      RnCorrespondenceCap.leastVal rows (RnUnitWrapping.pairWithRoots (n + 1))
        (RnUnitWrapping.pairTop (n + 1)) = ε₀ * ω + ε₀ :=
  RnFirstPairWitness.unit_wrapping_calibration_unconditional hR n

example {β : Ord} (hβ : ε₀ ≤ β) : PureR1.R1 ε₀ β :=
  RnFirstPairWitness.epsilon_reaches hβ

example (k1 k2 n : ℕ) (p : Matrix) (hp : p.inScope ([k1,k2].sum+n))
    (v : ℕ → Ord) (hv : ∀ i<n, v i<ε₀*ω) :
    sigma RnFirstPairWitness.S1 (· ≤ 1) false (ε₀*ω) p [k1,k2] v ↔
      sigma RnFirstPairWitness.S1 (· ≤ 1) false (ε₀*ω+ε₀) p [k1,k2] v :=
  RnFirstPairWitness.pure_sigma2 k1 k2 n p hp v hv

example {rows : Rows} (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    RnCompositionalCode.value 1 n = ε₀ * (ω + 1) + n :=
  serial_one_value hR n

example {rows : Rows} (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    RnCrossBlockCode.value 1 n = ε₀ * (ω + 1) + n :=
  interacting_one_value hR n

example {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    RnLimitRowCode.value 0 = ε₀ * (ω + 1) :=
  limit_sibling_zero_value hR

example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c s : ℕ} (hc : pattern 2 c) (hs : PairTailShape c s) :
    canonicalValue 2 c = ε₀ * (ω + 1) + ((size c - (s+2) : ℕ) : Ord) :=
  pairTail_value hR hc hs

example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c s : ℕ} (hc : pattern 2 c) (hs : PairTailShape c s) :
    valueIs rows 2 c (ε₀ * (ω + 1) + ((size c - (s+2) : ℕ) : Ord)) :=
  pairTail_valueIs hR hc hs

example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ε₀ * (ω + 1) < RnCrossBlockCode.value k n :=
  interacting_value_above_first_target hR hk n

example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k : ℕ} (hk : 0 < k) : ε₀ * (ω + 1) < RnLimitRowCode.value k :=
  limit_sibling_value_above_first_target hR hk

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let prefixes : Array Name := #[`LogicUnity.CrossRepo.RnFirstPairWitness, `LogicUnity.CrossRepo.RnFirstPairIntegration]
  let required : Array Name := #[
    `LogicUnity.CrossRepo.RnFirstPairWitness.extract_sorted_R1,
    `LogicUnity.CrossRepo.RnFirstPairWitness.extract_finset_R1,
    `LogicUnity.CrossRepo.RnFirstPairWitness.realizesR1_rel_iff,
    `LogicUnity.CrossRepo.RnFirstPairWitness.epsilon_reaches,
    `LogicUnity.CrossRepo.RnFirstPairWitness.pure_locality,
    `LogicUnity.CrossRepo.RnFirstPairWitness.reach_mul,
    `LogicUnity.CrossRepo.RnFirstPairWitness.cross_mul,
    `LogicUnity.CrossRepo.RnFirstPairWitness.reach_omega,
    `LogicUnity.CrossRepo.RnFirstPairWitness.cross_omega,
    `LogicUnity.CrossRepo.RnFirstPairWitness.exists_block_above,
    `LogicUnity.CrossRepo.RnFirstPairWitness.eval_transfer,
    `LogicUnity.CrossRepo.RnFirstPairWitness.block_transfer,
    `LogicUnity.CrossRepo.RnFirstPairWitness.pure_sigma2,
    `LogicUnity.CrossRepo.RnFirstPairWitness.pure_sigma_le2,
    `LogicUnity.CrossRepo.RnFirstPairWitness.firstPair_witness_of_presents,
    `LogicUnity.CrossRepo.RnFirstPairWitness.hasStrictSecond_of_presents,
    `LogicUnity.CrossRepo.RnFirstPairWitness.firstPair_eq_of_presents,
    `LogicUnity.CrossRepo.RnFirstPairWitness.firstSource_eq_epsilon_mul_omega,
    `LogicUnity.CrossRepo.RnFirstPairWitness.firstTarget_eq_epsilon_mul_omega_succ,
    `LogicUnity.CrossRepo.RnFirstPairWitness.unit_wrapping_calibration_unconditional,
    `LogicUnity.CrossRepo.RnFirstPairIntegration.serial_one_value,
    `LogicUnity.CrossRepo.RnFirstPairIntegration.interacting_one_value,
    `LogicUnity.CrossRepo.RnFirstPairIntegration.limit_sibling_zero_value,
    `LogicUnity.CrossRepo.RnFirstPairIntegration.pairTail_value,
    `LogicUnity.CrossRepo.RnFirstPairIntegration.pairTail_valueIs,
    `LogicUnity.CrossRepo.RnFirstPairIntegration.interacting_value_above_first_target,
    `LogicUnity.CrossRepo.RnFirstPairIntegration.limit_sibling_value_above_first_target]
  for name in required do
    match env.find? name with
    | some (.thmInfo _) | some (.defnInfo _) =>
      let bad := (← collectAxioms name).filter (!allowed.contains ·)
      unless bad.isEmpty do throwError "Unexpected axioms in {name}: {bad}"
    | _ => throwError "Required interface missing: {name}"
  let mut checked : Nat := 0
  let mut theoremCount : Nat := 0
  for taskPrefix in prefixes do
    let mut count : Nat := 0
    for (name, info) in env.constants.toList do
      if taskPrefix.isPrefixOf name || taskPrefix.isPrefixOf (privateToUserName name) then
        if let .axiomInfo _ := info then throwError "Declared axiom: {name}"
        if info.isTheorem then theoremCount := theoremCount + 1
        if info.isTheorem || info.isDefinition then
          let bad := (← collectAxioms name).filter (!allowed.contains ·)
          unless bad.isEmpty do throwError "Unexpected axioms in {name}: {bad}"
          count := count + 1
    if count = 0 then throwError "Empty task namespace {taskPrefix}"
    logInfo m!"First-pair integration audit: {count} declarations in {taskPrefix}"
    checked := checked + count
  if checked < required.size then throwError "Too few audited declarations"
  logInfo m!"First-pair integration audit passed: {checked} declarations, {theoremCount} theorems, {required.size} required interfaces, 13 typed examples; allowed axioms propext, Classical.choice, Quot.sound"
