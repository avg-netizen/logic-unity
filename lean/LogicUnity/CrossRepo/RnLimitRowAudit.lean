import LogicUnity.CrossRepo.RnLimitRowCompatibility

/-! Acceptance gate for finite limit-row source placement.
Every declaration in the three new namespaces receives transitive axiom audit.
The typed interfaces retain coverability only in the generic theorem;
concrete original-code covers follow solely from the pure-R2 presentation. -/

open OriginalProblems.Patterns Ordinal
open LogicUnity.TrackA LogicUnity.CrossRepo
open RnCorrespondenceCap RnWrappingMinima RnSerialMinima RnFirstPairMinima RnUnitWrapping
open RnLimitRowMinima RnLimitRowCode RnLimitRowCompatibility
open Proofs.N61

example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hne : ∃ f, Cov rows P f) {d : Fin P.n}
    (ht : CrossingTailTop P d) :
    IsLeast {f | Cov rows P f} (minimumMap rows P) :=
  isLeast_of_crossingTailTop hR h1 h2 hne ht

example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} {a : Ord} (hne : ∃ f, CovAbove rows P a f) {d : Fin P.n}
    (ht : CrossingTailTop P d) :
    IsLeast {f | CovAbove rows P a f} (minimumAbove rows P a) :=
  isLeastAbove_of_crossingTailTop hR h1 h2 hne ht

example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hne : ∃ f, Cov rows P f) {d : Fin P.n}
    (ht : CrossingTailTop P d) (i : Fin P.n) (hi : d ≤ i) :
    minimumMap rows P i = minimumMap rows P d + ((i.val-d.val : ℕ) : Ord) :=
  minimumMap_tail_eq hR h1 h2 hne ht i hi

example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} {a : Ord} (hne : ∃ f, CovAbove rows P a f) {d : Fin P.n}
    (ht : CrossingTailTop P d) (i : Fin P.n) (hi : d ≤ i) :
    minimumAbove rows P a i = minimumAbove rows P a d + ((i.val-d.val : ℕ) : Ord) :=
  minimumAbove_tail_eq hR h1 h2 hne ht i hi

example (k : ℕ) :
    HasRankU (source k) ((ω : Ord) ^ ((ω : Ord) ^ J ((k+1 : ℕ) : Ord) 0)) :=
  source_rank k

example : source 0 = pEp := source_zero
example (k : ℕ) : NoEmptyUnit (source k) := source_noEmptyUnit k
example (k : ℕ) : pattern 2 (siblingCode k) := siblingCode_pattern k

example {rows : Rows} (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    IsLeast {f | covers rows 2 (siblingCode k) f}
      (minimumMap rows (diagram k) ∘ fromCodeIndex k) :=
  original_isLeast hR k

example {rows : Rows} (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    valueIs rows 2 (siblingCode k) (value k) := value_spec hR k

example {rows : Rows} (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    value k = minimumMap rows (diagram k) (pivot k) + (k : Ord) :=
  value_eq_pivot_add hR k

example {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    value 0 = firstTarget rows := value_zero_eq_firstTarget hR

example {rows : Rows} (hR : presents (· ≤ 2) false rows) (k l : ℕ) :
    U.t (source k) < U.t (source l) ↔
      canonicalValue 2 (siblingCode k) < canonicalValue 2 (siblingCode l) :=
  rank_lt_iff_value_lt hR k l

example {rows : Rows} (hR : presents (· ≤ 2) false rows) (k l : ℕ) :
    U.t (source k) ≤ U.t (source l) ↔
      canonicalValue 2 (siblingCode k) ≤ canonicalValue 2 (siblingCode l) :=
  rank_le_iff_value_le hR k l

example {rows : Rows} (hR : presents (· ≤ 2) false rows) (k l : ℕ) :
    U.t (source k) = U.t (source l) ↔
      canonicalValue 2 (siblingCode k) = canonicalValue 2 (siblingCode l) :=
  rank_eq_iff_value_eq hR k l

example {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    StrictMono (fun k => minimumMap rows (diagram k) (unitSource k)) :=
  minimum_source_strictMono hR

example {rows : Rows} (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    firstTarget rows + (n : Ord) < minimumMap rows (diagram k) (unitSource k) :=
  firstTarget_add_nat_lt_source hR hk n

example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k l : ℕ} (hkl : k < l) (n : ℕ) :
    value k + (n : Ord) < minimumMap rows (diagram l) (unitSource l) :=
  value_add_nat_lt_later_source hR hkl n

example (m k : ℕ) :
    U.E m (source (k+1)) =
      .child .nil (.child .nil (U.repUnit (2^m) .nil (leaves (k+1)))) :=
  source_E_succ m k

example (m k : ℕ) :
    U.t (U.E m (source (k+1))) =
      (ω : Ord) ^ ((ω : Ord) ^ ((J ((k+1 : ℕ) : Ord))^[2^m] 0)) :=
  source_E_succ_value m k

example (k l : ℕ) : U.E 1 (source (k+1)) ≠ source l := source_E_not_in_family k l

example (k : ℕ) :
    U.t (source k) < U.t (U.E 1 (source (k+1))) ∧
      U.t (U.E 1 (source (k+1))) < U.t (source (k+1)) :=
  source_E_rank_between k

example (k l : ℕ) : U.t (U.E 1 (source (k+1))) ≠ U.t (source l) :=
  source_E_rank_not_in_family k l

example (k : ℕ) :
    (∀ m, U.t (U.E m (source k)) < U.t (source k)) ∧
      (⨆ m : ℕ, U.t (U.E (m+1) (source k))) = U.t (source k) :=
  source_E_facts k

example {rows : Rows} (hR : presents (· ≤ 2) false rows) (k : ℕ)
    {f : Fin (size (siblingCode k)) → Ord}
    (hf : IsLeast {g | covers rows 2 (siblingCode k) g} f) :
    f = minimumMap rows (diagram k) ∘ fromCodeIndex k :=
  hf.unique (original_isLeast hR k)

example : ε₀ ^ (2 : Ord) < J 2 0 := epsilon_sq_lt_Jtwo_zero

example {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    value 1 < RnCrossBlockCode.value 2 0 := limit_one_value_lt_two_chain hR

example {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    U.t (RnCrossBlockSource.rootedSource [0,0] 0) < U.t (source 1) ∧
      canonicalValue 2 (siblingCode 1) < canonicalValue 2 (RnCrossBlockCode.chainCode 2 0) :=
  rank_value_order_reversal hR

example {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    ¬ ∃ H : Ord → Ord, Monotone H ∧
      H (U.t (RnCrossBlockSource.rootedSource [0,0] 0)) =
        canonicalValue 2 (RnCrossBlockCode.chainCode 2 0) ∧
      H (U.t (source 1)) = canonicalValue 2 (siblingCode 1) :=
  no_monotone_joint_calibration hR

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let prefixes := #[`LogicUnity.CrossRepo.RnLimitRowMinima,`LogicUnity.CrossRepo.RnLimitRowCode,
    `LogicUnity.CrossRepo.RnLimitRowCompatibility]
  let required := #[
    `LogicUnity.CrossRepo.RnLimitRowMinima.strictMono_add_sub_le,
    `LogicUnity.CrossRepo.RnLimitRowMinima.truncateTail_prefix,
    `LogicUnity.CrossRepo.RnLimitRowMinima.truncateTail_tail,
    `LogicUnity.CrossRepo.RnLimitRowMinima.truncateTail_le,
    `LogicUnity.CrossRepo.RnLimitRowMinima.truncateTail_strictMono,
    `LogicUnity.CrossRepo.RnLimitRowMinima.cov_truncateTail,
    `LogicUnity.CrossRepo.RnLimitRowMinima.covAbove_truncateTail,
    `LogicUnity.CrossRepo.RnLimitRowMinima.truncateTail_lt_of_isLimit,
    `LogicUnity.CrossRepo.RnLimitRowMinima.minimizing_source_attains_pivot,
    `LogicUnity.CrossRepo.RnLimitRowMinima.minimumMap_cov_of_crossingTailTop,
    `LogicUnity.CrossRepo.RnLimitRowMinima.isLeast_of_crossingTailTop,
    `LogicUnity.CrossRepo.RnLimitRowMinima.minimumMap_tail_eq,
    `LogicUnity.CrossRepo.RnLimitRowMinima.minimumAbove_cov_of_crossingTailTop,
    `LogicUnity.CrossRepo.RnLimitRowMinima.isLeastAbove_of_crossingTailTop,
    `LogicUnity.CrossRepo.RnLimitRowMinima.minimumAbove_tail_eq,
    `LogicUnity.CrossRepo.RnLimitRowCode.leaves_value,
    `LogicUnity.CrossRepo.RnLimitRowCode.source_value,
    `LogicUnity.CrossRepo.RnLimitRowCode.source_rank,
    `LogicUnity.CrossRepo.RnLimitRowCode.source_zero,
    `LogicUnity.CrossRepo.RnLimitRowCode.source_rank_strictMono,
    `LogicUnity.CrossRepo.RnLimitRowCode.leaves_noEmptyUnit,
    `LogicUnity.CrossRepo.RnLimitRowCode.source_noEmptyUnit,
    `LogicUnity.CrossRepo.RnLimitRowCode.source_E_succ,
    `LogicUnity.CrossRepo.RnLimitRowCode.source_E_succ_value,
    `LogicUnity.CrossRepo.RnLimitRowCode.siblingCode_size,
    `LogicUnity.CrossRepo.RnLimitRowCode.siblingCode_first,
    `LogicUnity.CrossRepo.RnLimitRowCode.siblingCode_second,
    `LogicUnity.CrossRepo.RnLimitRowCode.siblingCode_pattern,
    `LogicUnity.CrossRepo.RnLimitRowCode.top_greatest,
    `LogicUnity.CrossRepo.RnLimitRowCode.cov_of_covers,
    `LogicUnity.CrossRepo.RnLimitRowCode.covers_of_cov,
    `LogicUnity.CrossRepo.RnLimitRowCode.diagram_coverable,
    `LogicUnity.CrossRepo.RnLimitRowCode.diagram_crossingTail,
    `LogicUnity.CrossRepo.RnLimitRowCode.diagram_isLeast,
    `LogicUnity.CrossRepo.RnLimitRowCode.original_isLeast,
    `LogicUnity.CrossRepo.RnLimitRowCode.minimum_tail_eq,
    `LogicUnity.CrossRepo.RnLimitRowCode.minimum_top_eq,
    `LogicUnity.CrossRepo.RnLimitRowCode.value_spec,
    `LogicUnity.CrossRepo.RnLimitRowCode.value_attained,
    `LogicUnity.CrossRepo.RnLimitRowCode.value_le,
    `LogicUnity.CrossRepo.RnLimitRowCode.value_eq_minimum_top,
    `LogicUnity.CrossRepo.RnLimitRowCode.value_eq_pivot_add,
    `LogicUnity.CrossRepo.RnLimitRowCode.cov_prefix,
    `LogicUnity.CrossRepo.RnLimitRowCode.value_strictMono,
    `LogicUnity.CrossRepo.RnLimitRowCode.rank_lt_iff_value_lt,
    `LogicUnity.CrossRepo.RnLimitRowCode.rank_le_iff_value_le,
    `LogicUnity.CrossRepo.RnLimitRowCode.rank_eq_iff_value_eq,
    `LogicUnity.CrossRepo.RnLimitRowCode.cov_unit_pair,
    `LogicUnity.CrossRepo.RnLimitRowCode.cov_source_top,
    `LogicUnity.CrossRepo.RnLimitRowCode.zero_cov_iff_wrapped,
    `LogicUnity.CrossRepo.RnLimitRowCode.value_zero_eq_firstTarget,
    `LogicUnity.CrossRepo.RnLimitRowCode.minimum_source_strictMono,
    `LogicUnity.CrossRepo.RnLimitRowCode.firstTarget_add_nat_lt_source,
    `LogicUnity.CrossRepo.RnLimitRowCode.source_isLimit,
    `LogicUnity.CrossRepo.RnLimitRowCode.source_E_facts,
    `LogicUnity.CrossRepo.RnLimitRowCode.leaves_unitCount,
    `LogicUnity.CrossRepo.RnLimitRowCode.source_unitCount,
    `LogicUnity.CrossRepo.RnLimitRowCode.repUnit_unitCount,
    `LogicUnity.CrossRepo.RnLimitRowCode.source_E_unitCount,
    `LogicUnity.CrossRepo.RnLimitRowCode.source_E_not_in_family,
    `LogicUnity.CrossRepo.RnLimitRowCode.source_E_rank_between,
    `LogicUnity.CrossRepo.RnLimitRowCode.source_E_rank_not_in_family,
    `LogicUnity.CrossRepo.RnLimitRowCode.value_add_nat_lt_later_source,
    `LogicUnity.CrossRepo.RnLimitRowCompatibility.epsilon_sq_le_Jzero_twice,
    `LogicUnity.CrossRepo.RnLimitRowCompatibility.epsilon_sq_lt_Jtwo_zero,
    `LogicUnity.CrossRepo.RnLimitRowCompatibility.rooted_two_rank,
    `LogicUnity.CrossRepo.RnLimitRowCompatibility.rooted_two_rank_lt_limit_one,
    `LogicUnity.CrossRepo.RnLimitRowCompatibility.cov_prefix_of_two_chain,
    `LogicUnity.CrossRepo.RnLimitRowCompatibility.limit_one_value_lt_two_chain,
    `LogicUnity.CrossRepo.RnLimitRowCompatibility.rank_value_order_reversal,
    `LogicUnity.CrossRepo.RnLimitRowCompatibility.no_monotone_joint_calibration]
  for name in required do
    match env.find? name with
    | some (.thmInfo _) => pure ()
    | _ => throwError "Required theorem missing or not a theorem: {name}"
  let mut checked : Nat := 0
  let mut theoremCount : Nat := 0
  for (name, info) in env.constants.toList do
    if prefixes.any (fun ns => ns.isPrefixOf (privateToUserName name)) then
      if let .axiomInfo _ := info then
        throwError "Unexpected axiom declaration: {name}"
      let unexpected := (← collectAxioms name).filter (!allowed.contains ·)
      unless unexpected.isEmpty do
        throwError "Unexpected transitive axioms in {name}: {unexpected}"
      checked := checked + 1
      if let .thmInfo _ := info then
        theoremCount := theoremCount + 1
  if theoremCount < required.size then
    throwError "Fewer audited theorems than required interfaces"
  logInfo m!"R_n limit-row audit passed: {checked} declarations, {theoremCount} theorems, {required.size} required interfaces, 29 typed examples; allowed axioms: propext, Classical.choice, Quot.sound"
