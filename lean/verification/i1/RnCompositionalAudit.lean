import LogicUnity.CrossRepo.RnCompositionalAlgorithm
import LogicUnity.CrossRepo.RnCompositionalMinima

/-! Complete acceptance gate for the serial-unit Candidate A correspondence.
Recognition, actual original values, comparison, complete range, and simultaneous
minima are checked separately. The finite executable cases have fixed bounds. -/

open OriginalProblems.Patterns Ordinal
open LogicUnity.TrackA LogicUnity.CrossRepo
open RnCorrespondenceCap RnWrappingMinima RnSerialMinima RnCodedMinima RnUnitWrapping
open RnCompositionalSource RnCompositionalCode RnCompositionalComparison
open RnCompositionalRange RnCompositionalAlgorithm RnCompositionalMinima
open Proofs.N61

example (ms : List ℕ) (n : ℕ) :
    HasRankU (source ms n) (ε₀ * (ms.length : Ordinal) + (n : Ordinal)) := source_rank ms n

example (ms : List ℕ) (n : ℕ) : NoEmptyUnit (source ms n) := noEmptyUnit_source ms n

example : Primrec₂ encode := primrec_encode

example {ms : List ℕ} (hms : ms ≠ []) (n : ℕ) : pattern 2 (encode ms n) :=
  encode_pattern hms n

example {rows : Rows} (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    valueIs rows 2 (serialCode k n) (value k n) := value_spec hR (by omega)

example {rows : Rows} (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    value k n = value k 0 + (n : Ord) := value_tail_eq hR hk n

example {rows : Rows} (hR : presents (· ≤ 2) false rows) {k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (n m : ℕ) :
    value k n < value l m ↔ k < l ∨ k = l ∧ n < m := value_lt_iff hR hk hl n m

example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {ms ns : List ℕ} (hms : ms ≠ []) (hns : ns ≠ []) (n m : ℕ) :
    U.t (source ms n) < U.t (source ns m) ↔
      canonicalValue 2 (encode ms n) < canonicalValue 2 (encode ns m) :=
  rank_value_lt_iff hR hms hns n m

example : Primrec admit := primrec_admit
example : Computable test := computable_test

example {rows : Rows} (hR : presents (· ≤ 2) false rows) {c d : ℕ}
    (hc : admit c = true) (hd : admit d = true) :
    test (c,d) = true ↔ canonicalValue 2 c ≤ canonicalValue 2 d := test_spec hR hc hd

example {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    Nonempty ((canonicalValue 2 '' {c | pattern 2 c ∧ SerialImage c}) ≃o Set.Iio ((ω : Ord) * ω)) :=
  ⟨serialImageValueOrderIso hR⟩

example {rows : Rows} (hzero : ∀ a b, rows 0 a b ↔ a ≤ b) (m n : ℕ)
    (f : Fin (size (serialCode (m + 1) n)) → Ord) :
    covers rows 2 (serialCode (m + 1) n) f ↔
      Cov rows (diagram m n) (f ∘ diagramToCode m n) :=
  original_covers_iff_serial_cov hzero m n f

example {rows : Rows} (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    IsLeast {f | covers rows 2 (serialCode k n) f} (codeMinimum rows (serialCode k n)) :=
  serialCode_minimum_isLeast hR hk n

example {rows : Rows} (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    covers rows 2 (serialCode k n) (codeMinimum rows (serialCode k n)) ∧
      IsGreatest (Set.range (codeMinimum rows (serialCode k n))) (value k n) :=
  serialCode_minimum_attains_value hR hk n

example {rows : Rows} (hR : presents (· ≤ 2) false rows) {k n : ℕ} (hk : 0 < k)
    {f : Fin (size (serialCode k n)) → Ord}
    (hf : IsLeast {g | covers rows 2 (serialCode k n) g} f) :
    f = codeMinimum rows (serialCode k n) := serialCode_minimum_unique hR hk hf

example {rows : Rows} (hR : presents (· ≤ 2) false rows) (m n : ℕ) :
    codeMinimum rows (serialCode (m + 1) n) =
      minimumMap rows (diagram m n) ∘ codeToDiagram m n :=
  serialCode_minimum_transport hR m n

example {rows : Rows} (hR : presents (· ≤ 2) false rows) (m : ℕ)
    (d : Fin (unitStack m).n) (hd : ∀ i, i ≤ d) :
    minimumMap rows (unitStack (m + 1)) =
      joinMap (minimumMap rows (unitStack m))
        (minimumAbove rows unitBlock (minimumMap rows (unitStack m) d)) :=
  unitStack_minimum_succ hR m d hd

example {rows : Rows} (hR : presents (· ≤ 2) false rows) (m n : ℕ)
    (d : Fin (diagram m n).n) (hd : ∀ i, i ≤ d) :
    minimumMap rows (diagram m (n + 1)) =
      joinMap (minimumMap rows (diagram m n))
        (minimumAbove rows singletonBlock (minimumMap rows (diagram m n) d)) :=
  diagram_minimum_tail_succ hR m n d hd

example (m n : ℕ) : Serial (diagram m n) ∧ FlatShape (diagram m n) (m + 1) n :=
  ⟨diagram_serial m n, diagram_flat m n⟩

#eval admit (serialCode 1 0)
#eval admit (serialCode 2 1)
#eval admit 0
#eval test (serialCode 1 2, serialCode 2 0)
#eval test (serialCode 2 0, serialCode 1 2)
#eval test (encode [0] 1, encode [7] 1)

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let prefixes := #[
    `LogicUnity.CrossRepo.RnCompositionalSource,
    `LogicUnity.CrossRepo.RnCompositionalCode,
    `LogicUnity.CrossRepo.RnCompositionalComparison,
    `LogicUnity.CrossRepo.RnCompositionalRange,
    `LogicUnity.CrossRepo.RnCompositionalAlgorithm,
    `LogicUnity.CrossRepo.RnCompositionalMinima]
  let required := #[
    `LogicUnity.CrossRepo.RnCompositionalSource.unitKids_value,
    `LogicUnity.CrossRepo.RnCompositionalSource.snocUnit_nil,
    `LogicUnity.CrossRepo.RnCompositionalSource.snocUnit_value,
    `LogicUnity.CrossRepo.RnCompositionalSource.units_value,
    `LogicUnity.CrossRepo.RnCompositionalSource.source_value,
    `LogicUnity.CrossRepo.RnCompositionalSource.source_rank,
    `LogicUnity.CrossRepo.RnCompositionalSource.units_singleton,
    `LogicUnity.CrossRepo.RnCompositionalSource.source_singleton,
    `LogicUnity.CrossRepo.RnCompositionalSource.noEmptyUnit_unitKids,
    `LogicUnity.CrossRepo.RnCompositionalSource.noEmptyUnit_snocUnit,
    `LogicUnity.CrossRepo.RnCompositionalSource.noEmptyUnit_units,
    `LogicUnity.CrossRepo.RnCompositionalSource.noEmptyUnit_source,
    `LogicUnity.CrossRepo.RnCompositionalSource.keyValue_lt_iff,
    `LogicUnity.CrossRepo.RnCompositionalSource.keyValue_eq_iff,
    `LogicUnity.CrossRepo.RnCompositionalSource.cmp_lt_iff,
    `LogicUnity.CrossRepo.RnCompositionalSource.cmp_eq_iff,
    `LogicUnity.CrossRepo.RnCompositionalSource.cmp_gt_iff,
    `LogicUnity.CrossRepo.RnCompositionalSource.cmp_source_lt,
    `LogicUnity.CrossRepo.RnCompositionalCode.serialCode_size,
    `LogicUnity.CrossRepo.RnCompositionalCode.serialCode_first,
    `LogicUnity.CrossRepo.RnCompositionalCode.serialCode_second,
    `LogicUnity.CrossRepo.RnCompositionalCode.serialCode_pattern,
    `LogicUnity.CrossRepo.RnCompositionalCode.serialCode_coverable,
    `LogicUnity.CrossRepo.RnCompositionalCode.value_spec,
    `LogicUnity.CrossRepo.RnCompositionalComparison.top_greatest,
    `LogicUnity.CrossRepo.RnCompositionalComparison.realizes_of_covers,
    `LogicUnity.CrossRepo.RnCompositionalComparison.covers_of_realizes,
    `LogicUnity.CrossRepo.RnCompositionalComparison.value_attained,
    `LogicUnity.CrossRepo.RnCompositionalComparison.value_le,
    `LogicUnity.CrossRepo.RnCompositionalComparison.realizes_prefix,
    `LogicUnity.CrossRepo.RnCompositionalComparison.value_tail_strict,
    `LogicUnity.CrossRepo.RnCompositionalComparison.tailLabel_realizes,
    `LogicUnity.CrossRepo.RnCompositionalComparison.tailLabel_top,
    `LogicUnity.CrossRepo.RnCompositionalComparison.value_le_tail,
    `LogicUnity.CrossRepo.RnCompositionalComparison.value_count_strict,
    `LogicUnity.CrossRepo.RnCompositionalComparison.value_lt_iff,
    `LogicUnity.CrossRepo.RnCompositionalComparison.cmp_value_lt,
    `LogicUnity.CrossRepo.RnCompositionalComparison.value_eq_iff,
    `LogicUnity.CrossRepo.RnCompositionalComparison.value_le_iff,
    `LogicUnity.CrossRepo.RnCompositionalComparison.cmp_value_eq,
    `LogicUnity.CrossRepo.RnCompositionalComparison.cmp_value_gt,
    `LogicUnity.CrossRepo.RnCompositionalComparison.encode_pattern,
    `LogicUnity.CrossRepo.RnCompositionalComparison.encode_cons,
    `LogicUnity.CrossRepo.RnCompositionalComparison.rank_value_lt_iff,
    `LogicUnity.CrossRepo.RnCompositionalComparison.rank_value_eq_iff,
    `LogicUnity.CrossRepo.RnCompositionalComparison.value_tail_eq,
    `LogicUnity.CrossRepo.RnCompositionalComparison.value_unit_gap,
    `LogicUnity.CrossRepo.RnCompositionalComparison.value_one_zero,
    `LogicUnity.CrossRepo.RnCompositionalComparison.value_one_tail,
    `LogicUnity.CrossRepo.RnCompositionalRange.position_lt_iff,
    `LogicUnity.CrossRepo.RnCompositionalRange.position_lt_omega_sq,
    `LogicUnity.CrossRepo.RnCompositionalRange.position_surjective,
    `LogicUnity.CrossRepo.RnCompositionalRange.value_position_lt_iff,
    `LogicUnity.CrossRepo.RnCompositionalRange.rangeKey_spec,
    `LogicUnity.CrossRepo.RnCompositionalRange.rangeKey_unique,
    `LogicUnity.CrossRepo.RnCompositionalRange.serialImage_pattern,
    `LogicUnity.CrossRepo.RnCompositionalRange.serialImage_value_range,
    `LogicUnity.CrossRepo.RnCompositionalAlgorithm.primrec_serialCode,
    `LogicUnity.CrossRepo.RnCompositionalAlgorithm.primrec_encode,
    `LogicUnity.CrossRepo.RnCompositionalAlgorithm.matchCount_spec,
    `LogicUnity.CrossRepo.RnCompositionalAlgorithm.admit_spec,
    `LogicUnity.CrossRepo.RnCompositionalAlgorithm.admit_pattern,
    `LogicUnity.CrossRepo.RnCompositionalAlgorithm.primrec_matchCount,
    `LogicUnity.CrossRepo.RnCompositionalAlgorithm.primrec_admit,
    `LogicUnity.CrossRepo.RnCompositionalAlgorithm.primrec_test,
    `LogicUnity.CrossRepo.RnCompositionalAlgorithm.computable_test,
    `LogicUnity.CrossRepo.RnCompositionalAlgorithm.test_spec,
    `LogicUnity.CrossRepo.RnCompositionalAlgorithm.serial_comparison_contract,
    `LogicUnity.CrossRepo.RnCompositionalAlgorithm.serial_original_contract,
    `LogicUnity.CrossRepo.RnCompositionalMinima.unitBlock_serial,
    `LogicUnity.CrossRepo.RnCompositionalMinima.singletonBlock_serial,
    `LogicUnity.CrossRepo.RnCompositionalMinima.unitStack_serial,
    `LogicUnity.CrossRepo.RnCompositionalMinima.tailStack_serial,
    `LogicUnity.CrossRepo.RnCompositionalMinima.diagram_serial,
    `LogicUnity.CrossRepo.RnCompositionalMinima.unitBlock_flat,
    `LogicUnity.CrossRepo.RnCompositionalMinima.FlatShape.sum_unit,
    `LogicUnity.CrossRepo.RnCompositionalMinima.FlatShape.sum_singleton,
    `LogicUnity.CrossRepo.RnCompositionalMinima.unitStack_flat,
    `LogicUnity.CrossRepo.RnCompositionalMinima.tailStack_flat,
    `LogicUnity.CrossRepo.RnCompositionalMinima.diagram_flat,
    `LogicUnity.CrossRepo.RnCompositionalMinima.FlatShape.toFlat_fromFlat,
    `LogicUnity.CrossRepo.RnCompositionalMinima.FlatShape.fromFlat_toFlat,
    `LogicUnity.CrossRepo.RnCompositionalMinima.FlatShape.cov_iff,
    `LogicUnity.CrossRepo.RnCompositionalMinima.diagramToCode_codeToDiagram,
    `LogicUnity.CrossRepo.RnCompositionalMinima.codeToDiagram_diagramToCode,
    `LogicUnity.CrossRepo.RnCompositionalMinima.original_covers_iff_serial_cov,
    `LogicUnity.CrossRepo.RnCompositionalMinima.serial_cov_iff_original_covers,
    `LogicUnity.CrossRepo.RnCompositionalMinima.diagram_coverable,
    `LogicUnity.CrossRepo.RnCompositionalMinima.diagram_minimum_isLeast,
    `LogicUnity.CrossRepo.RnCompositionalMinima.original_minimum_isLeast,
    `LogicUnity.CrossRepo.RnCompositionalMinima.codeMinimum_eq_of_isLeast,
    `LogicUnity.CrossRepo.RnCompositionalMinima.serialCode_minimum_transport,
    `LogicUnity.CrossRepo.RnCompositionalMinima.serialCode_minimum_isLeast,
    `LogicUnity.CrossRepo.RnCompositionalMinima.serialCode_minimum_unique,
    `LogicUnity.CrossRepo.RnCompositionalMinima.serialCode_minimum_attains_value,
    `LogicUnity.CrossRepo.RnCompositionalMinima.unitStack_minimum_succ,
    `LogicUnity.CrossRepo.RnCompositionalMinima.diagram_minimum_tail_succ,
    `LogicUnity.CrossRepo.RnCompositionalRange.serialValueOrderIso,
    `LogicUnity.CrossRepo.RnCompositionalRange.serialImageValueOrderIso]
  for name in required do
    match env.find? name with
    | some (.thmInfo _) | some (.defnInfo _) =>
      let unexpected := (← collectAxioms name).filter (!allowed.contains ·)
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in required theorem {name}: {unexpected}"
    | _ => throwError "Required theorem is missing or is not a theorem or definition: {name}"
  let mut checked : Nat := 0
  let mut theoremChecked : Nat := 0
  for taskPrefix in prefixes do
    let mut namespaceCount : Nat := 0
    for (name, info) in env.constants.toList do
      if taskPrefix.isPrefixOf name then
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
    logInfo m!"R_n compositional-correspondence audit: {namespaceCount} declarations in {taskPrefix}"
    checked := checked + namespaceCount
  if checked < required.size then
    throwError "The R_n compositional-correspondence audit found fewer declarations than required"
  logInfo m!"R_n compositional-correspondence axiom audit passed for {checked} declarations, including {required.size} required interfaces; allowed axioms: propext, Classical.choice, Quot.sound"



  logInfo m!"R_n compositional-correspondence theorem count: {theoremChecked}"
