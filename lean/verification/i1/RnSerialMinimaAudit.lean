import LogicUnity.CrossRepo.RnSerialMinima
import LogicUnity.CrossRepo.RnSuccessorMinima

/-! Anchored reflection and finite serial-composition acceptance gate. -/

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo
open RnCorrespondenceCap RnWrappingMinima RnTopTargetMinima RnSerialMinima
open RnUnitWrapping RnSuccessorMinima

example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {k : ℕ} (hk : 0 < k) (hK : allowed k) {a b c : Ord}
    (hab : rows k a b) (hca : c < a) {P : Pat2} {g : Fin P.n → Ord}
    (hg : CovAbove rows P c g) (hgb : ∀ i, g i < b) :
    ∃ f, CovAbove rows P c f ∧ ∀ i, f i < a :=
  coverAbove_reflect_below hR h1 h2 hk hK hab hca hg hgb

example {rows : Rows} {P : Pat2} {a b : Ord} (hab : a ≤ b)
    (hne : ∃ f, CovAbove rows P b f) : minimumAbove rows P a ≤ minimumAbove rows P b :=
  minimumAbove_mono hab hne

example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {P : Pat2} {a : Ord} (hne : ∃ f, CovAbove rows P a f)
    (d : Fin P.n) (hd : ∀ i, i ≤ d) (ht : SecondTargetsTop P d) :
    IsLeast {f | CovAbove rows P a f} (minimumAbove rows P a) :=
  isLeastAbove_of_secondTargetsTop hR (by decide) le_rfl hne d hd ht

example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} {a : Ord} (hne : ∃ f, CovAbove rows P a f)
    (d : Fin P.n) (hd : ∀ j, j ≤ d) (i : Fin P.n) {b : Ord}
    (hb : rows 2 (minimumAbove rows P a i) b) : b ≤ minimumAbove rows P a d :=
  minimumAbove_row_cap hR h1 h2 (by decide) h2 hne d hd i hb

example {rows : Rows} {P Q : Pat2} {f : Fin P.n → Ord} {g : Fin Q.n → Ord}
    (hf : Cov rows P f) (hg : Cov rows Q g) (hs : ∀ i j, f i < g j) :
    Cov rows (sumPat P Q) (joinMap f g) := cov_joinMap hf hg hs

example {rows : Rows} {P Q : Pat2} (d : Fin P.n) (hd : ∀ i, i ≤ d)
    {f : Fin P.n → Ord} {g : Fin Q.n → Ord}
    (hf : IsLeast {f | Cov rows P f} f)
    (hg : IsLeast {g | CovAbove rows Q (f d) g} g) :
    IsLeast {h | Cov rows (sumPat P Q) h} (joinMap f g) :=
  isLeast_sum_of_isLeastAbove d hd hf hg

example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {P : Pat2} (hS : Serial P) (hne : ∃ f, Cov rows P f) :
    IsLeast {f | Cov rows P f} (minimumMap rows P) :=
  serial_minimumMap_isLeast hR (by decide) le_rfl hS hne

example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {P : Pat2} (hS : Serial P) {a : Ord} (hne : ∃ f, CovAbove rows P a f) :
    IsLeast {f | CovAbove rows P a f} (minimumAbove rows P a) :=
  serial_minimumAbove_isLeast hR (by decide) le_rfl hS hne

example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {P Q : Pat2} (hP : Serial P) (hQ : Serial Q)
    (d : Fin P.n) (hd : ∀ i, i ≤ d) (hne : ∃ h, Cov rows (sumPat P Q) h) :
    minimumMap rows (sumPat P Q) =
      joinMap (minimumMap rows P) (minimumAbove rows Q (minimumMap rows P d)) :=
  serial_minimumMap_sum hR (by decide) le_rfl hP hQ d hd hne

example (m n : ℕ) : Serial (sumPat (pairWithRoots m) (pairWithRoots n)) :=
  .sum (.block (pairTop m) (fun i => Fin.le_last i) (pairWithRoots_secondTargetsTop m))
    (.block (pairTop n) (fun i => Fin.le_last i) (pairWithRoots_secondTargetsTop n))

example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {P : Pat2} (hS : Serial P) (hne : ∃ f, Cov rows P f)
    (d : Fin P.n) (hd : ∀ i, i ≤ d) (n : ℕ) :
    IsLeast {f | Cov rows (appendTail P n) f} (minimumMap rows (appendTail P n)) :=
  tail_isLeast d hd (serial_minimumMap_isLeast hR (by decide) le_rfl hS hne).1 n

example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {P : Pat2} (hS : Serial P) (hne : ∃ f, Cov rows P f)
    {g : Fin P.n → Ord} (hg : IsLeast {f | Cov rows P f} g) : g = minimumMap rows P :=
  hg.unique (serial_minimumMap_isLeast hR (by decide) le_rfl hS hne)

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let prefixes := #[`LogicUnity.CrossRepo.RnSerialMinima]
  let required := #[
    `LogicUnity.CrossRepo.RnSerialMinima.minimumAbove_attained,
    `LogicUnity.CrossRepo.RnSerialMinima.minimumAbove_le,
    `LogicUnity.CrossRepo.RnSerialMinima.anchor_lt_minimumAbove,
    `LogicUnity.CrossRepo.RnSerialMinima.minimumAbove_strictMono,
    `LogicUnity.CrossRepo.RnSerialMinima.minimumAbove_mono,
    `LogicUnity.CrossRepo.RnSerialMinima.coverAbove_reflect_below,
    `LogicUnity.CrossRepo.RnSerialMinima.minimumAbove_preserves_first,
    `LogicUnity.CrossRepo.RnSerialMinima.minimumAbove_row_cap,
    `LogicUnity.CrossRepo.RnSerialMinima.minimumAbove_cov_of_secondTargetsTop,
    `LogicUnity.CrossRepo.RnSerialMinima.isLeastAbove_of_secondTargetsTop,
    `LogicUnity.CrossRepo.RnSerialMinima.joinMap_left,
    `LogicUnity.CrossRepo.RnSerialMinima.joinMap_right,
    `LogicUnity.CrossRepo.RnSerialMinima.sumPat_left,
    `LogicUnity.CrossRepo.RnSerialMinima.sumPat_right,
    `LogicUnity.CrossRepo.RnSerialMinima.joinMap_strictMono,
    `LogicUnity.CrossRepo.RnSerialMinima.cov_joinMap,
    `LogicUnity.CrossRepo.RnSerialMinima.cov_sum_left,
    `LogicUnity.CrossRepo.RnSerialMinima.cov_sum_right,
    `LogicUnity.CrossRepo.RnSerialMinima.cov_sum_separated,
    `LogicUnity.CrossRepo.RnSerialMinima.joinMap_le,
    `LogicUnity.CrossRepo.RnSerialMinima.isLeast_sum_of_isLeastAbove,
    `LogicUnity.CrossRepo.RnSerialMinima.isLeastAbove_sum_of_isLeastAbove,
    `LogicUnity.CrossRepo.RnSerialMinima.isLeast_sum_commonTop,
    `LogicUnity.CrossRepo.RnSerialMinima.minimumMap_sum_commonTop,
    `LogicUnity.CrossRepo.RnSerialMinima.Serial.nonempty,
    `LogicUnity.CrossRepo.RnSerialMinima.Serial.greatest,
    `LogicUnity.CrossRepo.RnSerialMinima.serial_exists_isLeastAbove,
    `LogicUnity.CrossRepo.RnSerialMinima.serial_exists_isLeast,
    `LogicUnity.CrossRepo.RnSerialMinima.serial_minimumAbove_isLeast,
    `LogicUnity.CrossRepo.RnSerialMinima.serial_minimumMap_isLeast,
    `LogicUnity.CrossRepo.RnSerialMinima.serial_minimumMap_sum]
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
    logInfo m!"R_n serial-minima audit: {namespaceCount} theorems in {taskPrefix}"
    checked := checked + namespaceCount
  if checked < required.size then
    throwError "The R_n serial-minima audit found fewer theorems than required"
  logInfo m!"R_n serial-minima axiom audit passed for {checked} theorems, including {required.size} required interfaces; allowed axioms: propext, Classical.choice, Quot.sound"

