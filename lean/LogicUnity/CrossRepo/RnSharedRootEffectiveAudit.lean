import LogicUnity.CrossRepo.RnSharedRootEffective
import Lean

noncomputable section

/-! Enforced gate for the finite-key comparator and complete repaired value image. -/

open OriginalProblems.Patterns Ordinal
open Proofs.N61
open LogicUnity.CrossRepo.RnSharedRootBoundary (Key code)
open LogicUnity.CrossRepo.RnSharedRootEffective

example : ltB (.serial 2 999) (.serial 3 0) = true := by decide

example : leB (.rooted 4 8) (.rooted 4 8) = true := by decide

example : eqB (.iteration 7) (.iteration 7) = true := by decide

example : LogicUnity.CrossRepo.RnSharedRootEffective.compare (.serial 2 999) (.serial 3 0) = .lt := by decide

example : LogicUnity.CrossRepo.RnSharedRootEffective.compare (.rooted 4 8) (.rooted 4 7) = .gt := by decide

example : LogicUnity.CrossRepo.RnSharedRootEffective.compare (.iteration 7) (.iteration 7) = .eq := by decide

example : LogicUnity.CrossRepo.RnSharedRootEffective.compare (.serial 999 999) (.rooted 0 0) = .lt := by decide

example : LogicUnity.CrossRepo.RnSharedRootEffective.compare (.rooted 999 999) (.iteration 0) = .lt := by decide

example : LogicUnity.CrossRepo.RnSharedRootEffective.compare (.iteration 0) (.serial 999 999) = .gt := by decide

example {rows : Rows} (hR : presents (· ≤ 2) false rows) (p q : Key) :
    ltB p q = true ↔ canonicalValue 2 (code p) < canonicalValue 2 (code q) :=
  ltB_spec hR p q

example {rows : Rows} (hR : presents (· ≤ 2) false rows) (p q : Key) :
    leB p q = true ↔ canonicalValue 2 (code p) ≤ canonicalValue 2 (code q) :=
  leB_spec hR p q

example {rows : Rows} (hR : presents (· ≤ 2) false rows) (p q : Key) :
    eqB p q = true ↔ canonicalValue 2 (code p) = canonicalValue 2 (code q) :=
  eqB_spec hR p q

example {rows : Rows} (hR : presents (· ≤ 2) false rows) (p q : Key) :
    LogicUnity.CrossRepo.RnSharedRootEffective.compare p q = .lt ↔ canonicalValue 2 (code p) < canonicalValue 2 (code q) :=
  compare_lt_spec hR p q

example {rows : Rows} (hR : presents (· ≤ 2) false rows) (p q : Key) :
    LogicUnity.CrossRepo.RnSharedRootEffective.compare p q = .gt ↔ canonicalValue 2 (code q) < canonicalValue 2 (code p) :=
  compare_gt_spec hR p q

example {rows : Rows} (hR : presents (· ≤ 2) false rows) (p q : Key) :
    LogicUnity.CrossRepo.RnSharedRootEffective.compare p q = .eq ↔ canonicalValue 2 (code p) = canonicalValue 2 (code q) :=
  compare_eq_spec hR p q

example {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    Function.Injective code := code_injective hR

example {α : Ord} (hα : α < endpoint) : ∃ p : Key, position p = α :=
  position_surjective hα

example {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    ValueRange ≃o Set.Iio endpoint := valueOrderIso hR

example {c : ℕ} (hc : c ∈ CodeImage) : pattern 2 c := codeImage_pattern hc

example {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    (canonicalValue 2 '' {c | pattern 2 c ∧ c ∈ CodeImage}) ≃o
      Set.Iio (((ω : Ord) * ω) * 2 + ω) := imageValueOrderIso hR

/-- info: Ordering.lt -/
#guard_msgs in
#eval LogicUnity.CrossRepo.RnSharedRootEffective.compare (.serial 999 999) (.rooted 0 0)
/-- info: Ordering.lt -/
#guard_msgs in
#eval LogicUnity.CrossRepo.RnSharedRootEffective.compare (.rooted 999 999) (.iteration 0)
/-- info: Ordering.gt -/
#guard_msgs in
#eval LogicUnity.CrossRepo.RnSharedRootEffective.compare (.iteration 0) (.serial 999 999)
/-- info: Ordering.eq -/
#guard_msgs in
#eval LogicUnity.CrossRepo.RnSharedRootEffective.compare (.iteration 7) (.iteration 7)

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let prefixes : Array Name := #[`LogicUnity.CrossRepo.RnSharedRootEffective]
  let required : Array Name := #[
    `LogicUnity.CrossRepo.RnSharedRootEffective.keyLt,
    `LogicUnity.CrossRepo.RnSharedRootEffective.keyLtDecidable,
    `LogicUnity.CrossRepo.RnSharedRootEffective.ltB,
    `LogicUnity.CrossRepo.RnSharedRootEffective.leB,
    `LogicUnity.CrossRepo.RnSharedRootEffective.eqB,
    `LogicUnity.CrossRepo.RnSharedRootEffective.compare,
    `LogicUnity.CrossRepo.RnSharedRootEffective.keyLt_iff_value_lt,
    `LogicUnity.CrossRepo.RnSharedRootEffective.keyLt_or_eq_or_gt,
    `LogicUnity.CrossRepo.RnSharedRootEffective.keyLt_irrefl,
    `LogicUnity.CrossRepo.RnSharedRootEffective.keyLt_asymm,
    `LogicUnity.CrossRepo.RnSharedRootEffective.value_injective,
    `LogicUnity.CrossRepo.RnSharedRootEffective.code_injective,
    `LogicUnity.CrossRepo.RnSharedRootEffective.ltB_spec,
    `LogicUnity.CrossRepo.RnSharedRootEffective.leB_spec,
    `LogicUnity.CrossRepo.RnSharedRootEffective.eqB_spec,
    `LogicUnity.CrossRepo.RnSharedRootEffective.compare_eq_lt_iff,
    `LogicUnity.CrossRepo.RnSharedRootEffective.compare_eq_gt_iff,
    `LogicUnity.CrossRepo.RnSharedRootEffective.compare_eq_eq_iff,
    `LogicUnity.CrossRepo.RnSharedRootEffective.compare_lt_spec,
    `LogicUnity.CrossRepo.RnSharedRootEffective.compare_gt_spec,
    `LogicUnity.CrossRepo.RnSharedRootEffective.compare_eq_spec,
    `LogicUnity.CrossRepo.RnSharedRootEffective.source_lt_spec,
    `LogicUnity.CrossRepo.RnSharedRootEffective.endpoint_eq,
    `LogicUnity.CrossRepo.RnSharedRootEffective.position_lt_iff,
    `LogicUnity.CrossRepo.RnSharedRootEffective.value_position_lt_iff,
    `LogicUnity.CrossRepo.RnSharedRootEffective.position_lt_endpoint,
    `LogicUnity.CrossRepo.RnSharedRootEffective.position_surjective,
    `LogicUnity.CrossRepo.RnSharedRootEffective.rangeKey_unique,
    `LogicUnity.CrossRepo.RnSharedRootEffective.valueOrderIso,
    `LogicUnity.CrossRepo.RnSharedRootEffective.codeImage_pattern,
    `LogicUnity.CrossRepo.RnSharedRootEffective.image_value_range,
    `LogicUnity.CrossRepo.RnSharedRootEffective.imageValueOrderIso]
  for name in required do
    match env.find? name with
    | some (.thmInfo _) | some (.defnInfo _) =>
      let bad := (← collectAxioms name).filter (!allowed.contains ·)
      unless bad.isEmpty do throwError "Unexpected axioms in {name}: {bad}"
    | _ => throwError "Required interface missing: {name}"
  let mut checked : Nat := 0
  let mut theoremCount : Nat := 0
  let mut privateCount : Nat := 0
  for taskPrefix in prefixes do
    let mut count : Nat := 0
    for (name, info) in env.constants.toList do
      if taskPrefix.isPrefixOf name || taskPrefix.isPrefixOf (privateToUserName name) then
        if let .axiomInfo _ := info then throwError "Declared axiom: {name}"
        if info.isTheorem then theoremCount := theoremCount + 1
        if info.isTheorem || info.isDefinition then
          let bad := (← collectAxioms name).filter (!allowed.contains ·)
          unless bad.isEmpty do throwError "Unexpected axioms in {name}: {bad}"
          if isPrivateName name then privateCount := privateCount + 1
          count := count + 1
    if count = 0 then throwError "Empty implementation namespace: {taskPrefix}"
    logInfo m!"Shared-root effective audit: {count} declarations in {taskPrefix}"
    checked := checked + count
  logInfo m!"Shared-root effective audit passed: {checked} declarations, {theoremCount} theorems, {privateCount} private declarations, {required.size} required interfaces, 20 typed examples, 4 executable evaluations; allowed axioms propext, Classical.choice, Quot.sound"
