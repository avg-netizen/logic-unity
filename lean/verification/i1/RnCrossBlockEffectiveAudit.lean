import LogicUnity.CrossRepo.RnCrossBlockMixed

/-!
Acceptance gate for effective comparison on the mixed serial/interacting image.
The typed examples check original numeric admission, computation, cross-family
separation, exact value quotient, and the original all-row contract. The
namespace audit includes generated declarations and normalized private names.
-/

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo
open Proofs.N61

example : Primrec₂ RnCrossBlockCode.chainCode := RnCrossBlockAlgorithm.primrec_chainCode

example : Primrec₂ RnCrossBlockSource.encode := RnCrossBlockAlgorithm.primrec_encode

example (c : ℕ) : RnCrossBlockAlgorithm.admit c = true ↔
    ∃ k n, 0 < k ∧ c = RnCrossBlockCode.chainCode k n :=
  RnCrossBlockAlgorithm.admit_spec c

example (c : ℕ) : RnCrossBlockMixed.admit c = true ↔ RnCrossBlockRange.MixedImage c :=
  RnCrossBlockMixed.admit_spec c

example : Primrec RnCrossBlockMixed.admit := RnCrossBlockMixed.primrec_admit

example : Primrec RnCrossBlockMixed.test := RnCrossBlockMixed.primrec_test

example : Primrec RnCrossBlockMixed.testEq := RnCrossBlockMixed.primrec_testEq

example : Primrec RnCrossBlockMixed.testLt := RnCrossBlockMixed.primrec_testLt

example {rows : Rows} (hR : presents (· ≤ 2) false rows) {c : ℕ}
    (hc : RnCrossBlockMixed.admit c = true) :
    pattern 2 c ∧ valueIs rows 2 c (canonicalValue 2 c) :=
  (RnCrossBlockMixed.mixed_comparison_contract hR).1 c hc

example {rows : Rows} (hR : presents (· ≤ 2) false rows) {c d : ℕ}
    (hc : RnCrossBlockMixed.admit c = true) (hd : RnCrossBlockMixed.admit d = true) :
    RnCrossBlockMixed.test (c, d) = true ↔ canonicalValue 2 c ≤ canonicalValue 2 d :=
  RnCrossBlockMixed.test_spec hR hc hd

example {rows : Rows} (hR : presents (· ≤ 2) false rows) {c d : ℕ}
    (hc : RnCrossBlockMixed.admit c = true) (hd : RnCrossBlockMixed.admit d = true) :
    RnCrossBlockMixed.testEq (c, d) = true ↔ canonicalValue 2 c = canonicalValue 2 d :=
  RnCrossBlockMixed.testEq_spec hR hc hd

example {rows : Rows} (hR : presents (· ≤ 2) false rows) {c d : ℕ}
    (hc : RnCrossBlockMixed.admit c = true) (hd : RnCrossBlockMixed.admit d = true) :
    RnCrossBlockMixed.testLt (c, d) = true ↔ canonicalValue 2 c < canonicalValue 2 d :=
  RnCrossBlockMixed.testLt_spec hR hc hd

example {rows : Rows} (hR : presents (· ≤ 2) false rows) {k : ℕ}
    (hk : 2 ≤ k) (n l m : ℕ) (hl : 0 < l) :
    RnCompositionalCode.value l m < RnCrossBlockCode.value k n :=
  RnCrossBlockJump.old_value_lt_value hR hk n l m hl

example {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    Nonempty ((canonicalValue 2 '' {c | pattern 2 c ∧ RnCrossBlockRange.MixedImage c}) ≃o
      Set.Iio (((ω : Ord) * ω) * 2)) :=
  ⟨RnCrossBlockRange.mixedImageValueOrderIso hR⟩

example {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    (∀ c, RnCrossBlockMixed.admit c = true →
      pattern 2 c ∧ valueIs rows 2 c (canonicalValue 2 c)) ∧
    Computable RnCrossBlockMixed.test ∧
    (∀ c d, RnCrossBlockMixed.admit c = true → RnCrossBlockMixed.admit d = true →
      (RnCrossBlockMixed.test (c, d) = true ↔ canonicalValue 2 c ≤ canonicalValue 2 d)) ∧
    Nonempty ((canonicalValue 2 '' {c | pattern 2 c ∧ RnCrossBlockMixed.admit c = true}) ≃o
      Set.Iio (((ω : Ord) * ω) * 2)) :=
  RnCrossBlockMixed.mixed_comparison_contract hR

example : ∃ rows : Rows, presents (fun _ => True) false rows ∧
    (∀ c, RnCrossBlockMixed.admit c = true → valueIs rows 2 c (canonicalValue 2 c)) ∧
    Computable RnCrossBlockMixed.test ∧
    (∀ c d, RnCrossBlockMixed.admit c = true → RnCrossBlockMixed.admit d = true →
      (RnCrossBlockMixed.test (c, d) = true ↔ canonicalValue 2 c ≤ canonicalValue 2 d)) ∧
    Nonempty ((canonicalValue 2 '' {c | pattern 2 c ∧ RnCrossBlockMixed.admit c = true}) ≃o
      Set.Iio (((ω : Ord) * ω) * 2)) :=
  RnCrossBlockMixed.mixed_original_contract

-- Six fixed executable cases. Expected outputs: true, true, false, true, false, true.
/-- info: true -/
#guard_msgs in
#eval RnCrossBlockMixed.admit (RnCompositionalCode.serialCode 1 0)
/-- info: true -/
#guard_msgs in
#eval RnCrossBlockMixed.admit (RnCrossBlockCode.chainCode 2 0)
/-- info: false -/
#guard_msgs in
#eval RnCrossBlockMixed.admit 0
/-- info: true -/
#guard_msgs in
#eval RnCrossBlockMixed.test (RnCompositionalCode.serialCode 2 0, RnCrossBlockCode.chainCode 2 0)
/-- info: false -/
#guard_msgs in
#eval RnCrossBlockMixed.test (RnCrossBlockCode.chainCode 2 0, RnCompositionalCode.serialCode 2 0)
/-- info: true -/
#guard_msgs in
#eval RnCrossBlockMixed.testEq (RnCrossBlockCode.chainCode 1 1, RnCompositionalCode.serialCode 1 1)

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let prefixes := #[
    `LogicUnity.CrossRepo.RnCrossBlockAlgorithm,
    `LogicUnity.CrossRepo.RnCrossBlockRange,
    `LogicUnity.CrossRepo.RnCrossBlockMixed]
  let required := #[
    `LogicUnity.CrossRepo.RnCrossBlockAlgorithm.primrec_chainCode,
    `LogicUnity.CrossRepo.RnCrossBlockAlgorithm.primrec_encode,
    `LogicUnity.CrossRepo.RnCrossBlockAlgorithm.matchCount_spec,
    `LogicUnity.CrossRepo.RnCrossBlockAlgorithm.admit_spec,
    `LogicUnity.CrossRepo.RnCrossBlockAlgorithm.admit_pattern,
    `LogicUnity.CrossRepo.RnCrossBlockAlgorithm.primrec_matchCount,
    `LogicUnity.CrossRepo.RnCrossBlockAlgorithm.primrec_admit,
    `LogicUnity.CrossRepo.RnCrossBlockAlgorithm.primrec_test,
    `LogicUnity.CrossRepo.RnCrossBlockAlgorithm.computable_test,
    `LogicUnity.CrossRepo.RnCrossBlockAlgorithm.test_spec,
    `LogicUnity.CrossRepo.RnCrossBlockRange.endpoint_eq,
    `LogicUnity.CrossRepo.RnCrossBlockRange.mixedPosition_lt_endpoint,
    `LogicUnity.CrossRepo.RnCrossBlockRange.mixedPosition_surjective,
    `LogicUnity.CrossRepo.RnCrossBlockRange.mixedValue_position_lt_iff,
    `LogicUnity.CrossRepo.RnCrossBlockRange.mixedPosition_eq_of_value_eq,
    `LogicUnity.CrossRepo.RnCrossBlockRange.mixedValueOrderIso,
    `LogicUnity.CrossRepo.RnCrossBlockRange.mixedImage_pattern,
    `LogicUnity.CrossRepo.RnCrossBlockRange.mixedImage_value_range,
    `LogicUnity.CrossRepo.RnCrossBlockRange.mixedImageValueOrderIso,
    `LogicUnity.CrossRepo.RnCrossBlockMixed.admit_spec,
    `LogicUnity.CrossRepo.RnCrossBlockMixed.admit_pattern,
    `LogicUnity.CrossRepo.RnCrossBlockMixed.interacting_of_not_serial,
    `LogicUnity.CrossRepo.RnCrossBlockMixed.at_least_two_of_not_serial,
    `LogicUnity.CrossRepo.RnCrossBlockMixed.serial_lt_nonserial,
    `LogicUnity.CrossRepo.RnCrossBlockMixed.primrec_admit,
    `LogicUnity.CrossRepo.RnCrossBlockMixed.primrec_test,
    `LogicUnity.CrossRepo.RnCrossBlockMixed.computable_admit,
    `LogicUnity.CrossRepo.RnCrossBlockMixed.computable_test,
    `LogicUnity.CrossRepo.RnCrossBlockMixed.test_spec,
    `LogicUnity.CrossRepo.RnCrossBlockMixed.primrec_testEq,
    `LogicUnity.CrossRepo.RnCrossBlockMixed.testEq_spec,
    `LogicUnity.CrossRepo.RnCrossBlockMixed.primrec_testLt,
    `LogicUnity.CrossRepo.RnCrossBlockMixed.testLt_spec,
    `LogicUnity.CrossRepo.RnCrossBlockMixed.mixed_comparison_contract,
    `LogicUnity.CrossRepo.RnCrossBlockMixed.mixed_original_contract]
  for name in required do
    match env.find? name with
    | some (.thmInfo _) | some (.defnInfo _) =>
      let unexpected := (← collectAxioms name).filter (!allowed.contains ·)
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in required interface {name}: {unexpected}"
    | _ => throwError "Required interface is missing or is not a theorem/definition: {name}"
  let mut checked : Nat := 0
  let mut theoremChecked : Nat := 0
  let mut privateChecked : Nat := 0
  for taskPrefix in prefixes do
    let mut namespaceCount : Nat := 0
    let mut namespacePrivateCount : Nat := 0
    for (name, info) in env.constants.toList do
      if taskPrefix.isPrefixOf (privateToUserName name) then
        if let .axiomInfo _ := info then
          throwError "Unexpected axiom declaration: {name}"
        if info.isTheorem then
          theoremChecked := theoremChecked + 1
        if info.isTheorem || info.isDefinition then
          let unexpected := (← collectAxioms name).filter (!allowed.contains ·)
          unless unexpected.isEmpty do
            throwError "Unexpected axioms in {name}: {unexpected}"
          namespaceCount := namespaceCount + 1
          if isPrivateName name then
            namespacePrivateCount := namespacePrivateCount + 1
    if namespaceCount = 0 then
      throwError "No declarations found in required namespace {taskPrefix}"
    logInfo m!"Mixed effective audit: {namespaceCount} declarations ({namespacePrivateCount} private) in {taskPrefix}"
    checked := checked + namespaceCount
    privateChecked := privateChecked + namespacePrivateCount
  if checked < required.size then
    throwError "The audit found fewer declarations than required interfaces"
  logInfo m!"Mixed effective audit passed: {checked} declarations, {theoremChecked} theorems, {privateChecked} private declarations, {required.size} required interfaces; allowed propext, Classical.choice, Quot.sound"
