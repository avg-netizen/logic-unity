import LogicUnity.CrossRepo.RnTargetReachCodes
import LogicUnity.CrossRepo.RnCrossBlockCode

/-!
Target-to-top first-row minimum acceptance gate. It audits every definition
and theorem in the two target-reach namespaces and pins the required public
interfaces. The five guarded executable tests recognize relation shape only;
validity and ordinal comparison are separate assertions.
-/

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo
open RnCorrespondenceCap RnWrappingMinima RnTopTargetMinima RnSerialMinima
open RnCodedMinima RnTargetReachMinima RnTargetReachCodes
open Proofs.N61

example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {a b c : Ord} (hab : a ≤ b) (hac : rows 2 a c) (hbc : rows 1 b c) :
    rows 2 a b :=
  rowTwo_between_of_rowOne hR h1 h2 hab hac hbc

example {rows : Rows} (hR : presents (fun _ => True) true rows)
    {a b c : Ord} (hab : a ≤ b) (hac : rows 2 a c) (hbc : rows 1 b c) :
    rows 2 a b :=
  rowTwo_between_of_rowOne hR trivial trivial hab hac hbc

example {P : Pat2} (d : Fin P.n) (hd : ∀ j, j ≤ d)
    (hchain : ∀ i j, i ≤ j → P.rel 1 i j) : TargetsReachTop P d :=
  targetsReachTop_of_firstChain d hd hchain

example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hne : ∃ f, Cov rows P f)
    (d : Fin P.n) (hd : ∀ j, j ≤ d) (ht : TargetsReachTop P d) :
    IsLeast {f | Cov rows P f} (minimumMap rows P) :=
  isLeast_of_targetsReachTop hR h1 h2 hne d hd ht

example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hne : ∃ f, Cov rows P f)
    (d : Fin P.n) (hd : ∀ j, j ≤ d) (ht : TargetsReachTop P d)
    {g : Fin P.n → Ord} (hg : IsLeast {f | Cov rows P f} g) :
    g = minimumMap rows P :=
  unique_of_targetsReachTop hR h1 h2 hne d hd ht hg

example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} {a : Ord} (hne : ∃ f, CovAbove rows P a f)
    (d : Fin P.n) (hd : ∀ j, j ≤ d) (ht : TargetsReachTop P d) :
    IsLeast {f | CovAbove rows P a f} (minimumAbove rows P a) :=
  isLeastAbove_of_targetsReachTop hR h1 h2 hne d hd ht

example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} {a : Ord} (hne : ∃ f, CovAbove rows P a f)
    (d : Fin P.n) (hd : ∀ j, j ≤ d) (ht : TargetsReachTop P d) :
    CovAbove rows P a (minimumAbove rows P a) :=
  minimumAbove_cov_of_targetsReachTop hR h1 h2 hne d hd ht

example {P Q : Pat2} (hP : ReachSerial P) (hQ : ReachSerial Q) :
    ReachSerial (sumPat P Q) := .sum hP hQ

example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P Q : Pat2} (hP : ReachSerial P) (hQ : ReachSerial Q)
    (d : Fin P.n) (hd : ∀ i, i ≤ d) (hne : ∃ h, Cov rows (sumPat P Q) h) :
    minimumMap rows (sumPat P Q) =
      joinMap (minimumMap rows P) (minimumAbove rows Q (minimumMap rows P d)) :=
  reachSerial_minimumMap_sum hR h1 h2 hP hQ d hd hne

example {P : Pat2} (hP : Serial P) : ReachSerial P :=
  reachSerial_of_serial hP

example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {c : ℕ} (hc : pattern 2 c) (ht : TargetReachCode c)
    (hne : ∃ f, covers rows 2 c f) :
    IsLeast {f | covers rows 2 c f} (codeMinimum rows c) :=
  RnTargetReachCodes.coded_isLeast_of_coverable hR h1 h2 hc ht hne

example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c : ℕ} (hc : pattern 2 c) (ht : TargetReachCode c) :
    IsLeast {f | covers rows 2 c f} (codeMinimum rows c) :=
  RnTargetReachCodes.coded_isLeast hR hc ht

example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c : ℕ} (hc : pattern 2 c) (ht : TargetReachCode c) :
    covers rows 2 c (codeMinimum rows c) ∧
      IsGreatest (Set.range (codeMinimum rows c)) (canonicalValue 2 c) :=
  RnTargetReachCodes.coded_minimum_attains_canonical hR hc ht

example : Primrec targetReachTest := primrec_targetReachTest

example (c : ℕ) : targetReachTest c = true ↔ TargetReachCode c :=
  targetReachTest_spec c

example : TargetReachCode 0 ∧ ¬ pattern 2 0 := by
  constructor
  · intro i hi
    have h : ¬ i < size 0 := by simp [size]
    exact False.elim (h hi)
  · simp [pattern, size]

/-- info: true -/
#guard_msgs in
#eval targetReachTest (RnCrossBlockCode.chainCode 2 0)

/-- info: false -/
#guard_msgs in
#eval targetReachTest (RnCrossBlockCode.chainCode 2 1)

/-- info: false -/
#guard_msgs in
#eval targetReachTest (RnCompositionalCode.serialCode 2 0)

/-- info: true -/
#guard_msgs in
#eval targetReachTest (RnCompositionalCode.serialCode 1 0)

/-- info: true -/
#guard_msgs in
#eval targetReachTest 0

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let prefixes := #[
    `LogicUnity.CrossRepo.RnTargetReachMinima,
    `LogicUnity.CrossRepo.RnTargetReachCodes]
  let required := #[
    `LogicUnity.CrossRepo.RnTargetReachMinima.sigma_two_up_of_rowOne,
    `LogicUnity.CrossRepo.RnTargetReachMinima.rowTwo_between_of_rowOne,
    `LogicUnity.CrossRepo.RnTargetReachMinima.TargetsReachTop,
    `LogicUnity.CrossRepo.RnTargetReachMinima.targetsReachTop_of_secondTargetsTop,
    `LogicUnity.CrossRepo.RnTargetReachMinima.minimumMap_cov_of_targetsReachTop,
    `LogicUnity.CrossRepo.RnTargetReachMinima.isLeast_of_targetsReachTop,
    `LogicUnity.CrossRepo.RnTargetReachMinima.unique_of_targetsReachTop,
    `LogicUnity.CrossRepo.RnTargetReachMinima.minimumAbove_cov_of_targetsReachTop,
    `LogicUnity.CrossRepo.RnTargetReachMinima.isLeastAbove_of_targetsReachTop,
    `LogicUnity.CrossRepo.RnTargetReachMinima.reachSerial_exists_isLeastAbove,
    `LogicUnity.CrossRepo.RnTargetReachMinima.reachSerial_exists_isLeast,
    `LogicUnity.CrossRepo.RnTargetReachMinima.reachSerial_minimumAbove_isLeast,
    `LogicUnity.CrossRepo.RnTargetReachMinima.reachSerial_minimumMap_isLeast,
    `LogicUnity.CrossRepo.RnTargetReachMinima.reachSerial_minimumMap_sum,
    `LogicUnity.CrossRepo.RnTargetReachMinima.reachSerial_of_serial,
    `LogicUnity.CrossRepo.RnTargetReachMinima.targetsReachTop_of_firstChain,
    `LogicUnity.CrossRepo.RnTargetReachCodes.TargetReachCode,
    `LogicUnity.CrossRepo.RnTargetReachCodes.targetReachTest,
    `LogicUnity.CrossRepo.RnTargetReachCodes.targetReachTest_spec,
    `LogicUnity.CrossRepo.RnTargetReachCodes.primrec_targetReachTest,
    `LogicUnity.CrossRepo.RnTargetReachCodes.targetReachCode_iff,
    `LogicUnity.CrossRepo.RnTargetReachCodes.coded_isLeast_of_coverable,
    `LogicUnity.CrossRepo.RnTargetReachCodes.coded_isLeast,
    `LogicUnity.CrossRepo.RnTargetReachCodes.coded_minimum_attains_canonical,
    `LogicUnity.CrossRepo.RnTargetReachCodes.coded_isLeast_of_reachSerial]
  for name in required do
    match env.find? name with
    | some (.thmInfo _) | some (.defnInfo _) =>
      let unexpected := (← collectAxioms name).filter (!allowed.contains ·)
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in required interface {name}: {unexpected}"
    | _ => throwError "Required interface is missing or is not a theorem or definition: {name}"
  let mut checked : Nat := 0
  let mut theoremChecked : Nat := 0
  for taskPrefix in prefixes do
    let mut namespaceCount : Nat := 0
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
    if namespaceCount = 0 then
      throwError "No declarations found in required task namespace {taskPrefix}"
    logInfo m!"R_n target-reach audit: {namespaceCount} declarations in {taskPrefix}"
    checked := checked + namespaceCount
  if checked < required.size then
    throwError "The R_n target-reach audit found fewer declarations than required"
  logInfo m!"R_n target-reach axiom audit passed for {checked} declarations, including {required.size} required interfaces; allowed axioms: propext, Classical.choice, Quot.sound"
  logInfo m!"R_n target-reach theorem count: {theoremChecked}"
